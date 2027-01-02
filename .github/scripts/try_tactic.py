#!/usr/bin/env python3
"""Tries a tactic (lean/Tactics/<name>.tactic) on a random sample of the open claims, with Lean: how many it proves
and how long it takes. Run it in lean/ with the Prog modules of the claims built: those of the --sequences, e.g.
`lake build Prog.A017.A0170`, or all of them for a random sample.

usage: try_tactic.py TACTIC [--claims N] [--seed S] [--sequences A000045,A000071] [--jobs J] [--keep DIR]

It runs the script for each claim as the release does: a theorem `<program>.try` with `set_option maxHeartbeats
50000` whose proof is a call of the script function of the tactic, `sequence_tactic ... [sequence] [definitions]
[references]`, which fills in the slots (Tactics/Run.lean). The release writes that function to
Tactics/Generated/<name>.lean, here each Lean file defines it. The lemma files that the tactic imports
(Tactics/Lib/) are built first, after every change. A claim counts as proven when the theorem builds and uses
no axioms beyond propext, Classical.choice and Quot.sound. The release tries a tactic on all open claims; the trial run
of a pull request with the release's export is what counts, this is a quick check. Claims of sequences whose
canonical program is not integral are tried here, the release tries those another way, through witnesses.
"""

import argparse
import bisect
import concurrent.futures
import os
import random
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import check_proofs  # noqa: E402

HEARTBEATS = 50000
STANDARD_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
# The release follows references this deep (RefUnfoldDepth).
REFERENCE_DEPTH = 4
# A file imports the modules of its claims: loading Mathlib takes most of the time of a small file.
CLAIMS_PER_FILE = 25

# The patterns start with a newline, not `^` with re.M: much faster on the 1 GB of Prog.
NAMESPACE = re.compile(r'\nnamespace (\S+)\n')
SECTION = re.compile(r'\nnamespace (A\d{6})\.P(\d+)\n(.*?)\nend \1\.P\2\n', re.S)
DEF = re.compile(r'^def (\S+)', re.M)
SPEC = re.compile(r'\ndef P(\d+)\.Spec : Prop :=')
PROVEN = re.compile(r'\ntheorem P(\d+)\.correct\b|\n/-! `P(\d+)\.correct` is a hand-written proof in `')
CANONICAL = re.compile(r'\ndef (A\d{6}) \(n : ℕ\)[^\n]*\n\s*(?:[^\n]*?)\b\1\.P(\d+)\.')
REFERENCE = re.compile(r'\b(A\d{6})\b(?!\.)')
AXIOMS = re.compile(r"'([^']+)' (depends on axioms: \[([^\]]*)\]|does not depend on any axioms)")
ERROR = re.compile(r'^[^\n]*?:(\d+):\d+: error', re.M)


def programs(text):
    """{(sequence, hash): (def names, references)} of the programs in the text of a Seq or Prog module."""
    return {(m.group(1), m.group(2)): ([f'{m.group(1)}.P{m.group(2)}.{name}' for name in DEF.findall(m.group(3))],
                                       set(REFERENCE.findall(m.group(3))) - {m.group(1)})
            for m in SECTION.finditer(text)}


def read_project(repo, lean_dir, sequences=None):
    """The canonical programs {sequence: (def names, references)} and the open claims [(sequence, hash, def names,
    references, module)], of the given sequences only if there are."""
    canonical = {}
    for path in check_proofs.lean_files(os.path.join(lean_dir, 'Seq')):
        with open(path, encoding='utf-8') as f:
            text = f.read()
        found = programs(text)
        for m in CANONICAL.finditer(text):
            if (m.group(1), m.group(2)) in found:
                canonical[m.group(1)] = found[(m.group(1), m.group(2))]
    paths = sorted({os.path.join(repo.root, repo.prog_path(s)) for s in sequences}) if sequences else \
        check_proofs.lean_files(os.path.join(lean_dir, 'Prog'))
    claims = []
    for path in paths:
        if not os.path.isfile(path):
            continue
        with open(path, encoding='utf-8') as f:
            text = f.read()
        found = programs(text)
        module = os.path.relpath(path, lean_dir)[:-len('.lean')].replace(os.sep, '.')
        # The claims and proofs are in `namespace Axxxxxx`, after the programs.
        namespaces = [(m.start(), m.group(1)) for m in NAMESPACE.finditer(text)]
        def sequence_at(pos):
            return namespaces[bisect.bisect_right(namespaces, (pos, '\uffff')) - 1][1]
        proven = {(sequence_at(m.start()), m.group(1) or m.group(2)) for m in PROVEN.finditer(text)}
        for m in SPEC.finditer(text):
            key = (sequence_at(m.start()), m.group(1))
            if key not in proven and key in found and key[0] in canonical and (not sequences or key[0] in sequences):
                claims.append((*key, *found[key], module))
    return canonical, claims


def references(sequence, refs, canonical):
    """The names that unfold the references, as the release lists them: each referenced sequence with a definition
    and the definitions of its canonical program, level by level, the ones their programs reference next."""
    names, seen, level = [], {sequence}, set(refs) | set(canonical[sequence][1])
    for _ in range(REFERENCE_DEPTH):
        following = set()
        for ref in sorted(level):
            if ref not in canonical or ref in seen:
                continue
            seen.add(ref)
            names += [ref] + canonical[ref][0]
            following |= canonical[ref][1]
        level = following
        if not level:
            break
    return names


def script_function(name, script):
    """The name and the lines of the script function of a tactic, as the release writes it to
    Tactics/Generated/<name>.lean. Under a name of its own: the tactic may be one that is released."""
    function = f'Tactics.Trial.{name}'
    # A raw string, a script has no quote (check_proofs.check_tactic).
    return function, [f'def {function} (c : SequenceTactics.Claim) : Option String :=',
                      *f'  SequenceTactics.fill r#"{script}"# c'.split('\n'), '', f'register_sequence_tactic {function}', '']


def call(function, sequence, definitions, refs):
    """The proof of a claim by the tactic, as the release writes it."""
    return f'sequence_tactic {function} [{sequence}] [{", ".join(definitions)}] [{", ".join(refs)}]'


def run_file(lake, lean_dir, path, timeout):
    """Lean's output of a file, None after the timeout."""
    with subprocess.Popen([lake, 'env', 'lean', path], cwd=lean_dir, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                          text=True) as process:
        try:
            return process.communicate(timeout=timeout)[0]
        except subprocess.TimeoutExpired:
            # Lean is a child of `lake env`, and stopping lake alone leaves it running. Not on Windows.
            if os.name != 'nt':
                try:
                    found = subprocess.run(['pgrep', '-P', str(process.pid)], capture_output=True, text=True)
                    for child in found.stdout.split():
                        os.kill(int(child), signal.SIGKILL)
                except OSError:
                    pass  # no pgrep, or Lean has ended
            process.kill()
            return None


def main():
    parser = argparse.ArgumentParser(description=__doc__.split('\n\n')[0])
    parser.add_argument('tactic', help='the tactic file, e.g. Tactics/my_tactic.tactic')
    parser.add_argument('--claims', type=int, default=200, help='the claims to try it on, default 200')
    parser.add_argument('--seed', type=int, default=1)
    parser.add_argument('--sequences', help='only claims of these sequences, comma separated')
    parser.add_argument('--jobs', type=int, default=max(1, min(8, (os.cpu_count() or 2) // 2)))
    parser.add_argument('--timeout', type=int, default=1200, help=f'seconds for a file of up to {CLAIMS_PER_FILE} claims')
    parser.add_argument('--keep', help='write the Lean files to this dir and keep them')
    parser.add_argument('--lean-dir', default='.', help='the lean/ dir of the repository, default: the working dir')
    args = parser.parse_args()

    lean_dir = os.path.abspath(args.lean_dir)
    if not os.path.isdir(os.path.join(lean_dir, 'Prog')):
        sys.exit(f'{lean_dir} has no Prog dir: run this in lean/ or give --lean-dir.')
    # The checks of the tactic first, as on a pull request.
    repo = check_proofs.Repo(os.path.dirname(lean_dir), 'HEAD')
    report = check_proofs.Report()
    files = check_proofs.named_files(repo, [args.tactic], report)
    check_proofs.check_files(repo, files, report)
    errors = [f for f in report.findings.values() if f.level == 'error']
    for f in errors:
        print(f)
    if errors:
        sys.exit(1)
    if not report.tactics:
        sys.exit(f'{args.tactic} is not a tactic, it is lean/Tactics/<name>.tactic.')
    path, _, script = report.tactics[0]
    lemmas, script = check_proofs.split_lemmas(script)
    uses_references = '{references}' in script
    function, function_lines = script_function(check_proofs.TACTIC_PATH.search(path).group(1), script)
    lake = os.environ.get('LAKE', 'lake')
    # Lean takes a compiled file as it is, also when its source is newer: lake looks.
    if lemmas and subprocess.run([lake, 'build', *lemmas], cwd=lean_dir).returncode != 0:
        sys.exit('The lemma files of the tactic do not build.')

    start = time.time()
    canonical, claims = read_project(repo, lean_dir, set(args.sequences.split(',')) if args.sequences else None)
    print(f'{len(claims)} open claims in Prog ({time.time() - start:.0f} s to read the project)', flush=True)
    if uses_references:
        # A claim has references when a program of it uses a sequence with a definition.
        claims = [c for c in claims if any(ref in canonical for ref in c[3] | canonical[c[0]][1])]
        print(f'{len(claims)} of them have references, the tactic uses {{references}}')
    applicable = len(claims)
    random.Random(args.seed).shuffle(claims)
    attempts = sorted(((sequence, hash_, defs + canonical[sequence][0], references(sequence, refs, canonical), module)
                       for sequence, hash_, defs, refs, module in claims[:args.claims]), key=lambda a: (a[4], a[0], a[1]))
    if not attempts:
        sys.exit('No claims to try it on.')

    work = args.keep or tempfile.mkdtemp(prefix='try-tactic-')
    os.makedirs(work, exist_ok=True)
    batches = []  # the Lean files, (path, [(theorem, first line, last line)])
    for i in range(0, len(attempts), CLAIMS_PER_FILE):
        batch = attempts[i:i + CLAIMS_PER_FILE]
        lines = ['import SequenceMachineLib.Basic', 'import Mathlib.Tactic', 'import Tactics.Run']
        lines += [f'import {module}' for module in lemmas + sorted({a[4] for a in batch})] + [''] + function_lines
        theorems = []
        for sequence, hash_, definitions, ref_names, _ in batch:
            name = f'{sequence}.P{hash_}'
            first = len(lines) + 1
            lines += [f'set_option maxHeartbeats {HEARTBEATS} in', f'theorem {name}.try : {name}.Spec := by']
            lines += ['  ' + call(function, sequence, definitions, ref_names), '', f'#print axioms {name}.try', '']
            theorems.append((f'{name}.try', first, len(lines)))
        path = os.path.join(work, f'claims_{i // CLAIMS_PER_FILE}.lean')
        with open(path, 'w', encoding='utf-8') as f:
            f.write('\n'.join(lines))
        batches.append((path, theorems))

    proved, failed, timeouts = [], [], 0
    start = time.time()
    with concurrent.futures.ThreadPoolExecutor(args.jobs) as pool:
        futures = {pool.submit(run_file, lake, lean_dir, path, args.timeout): (path, theorems) for path, theorems in batches}
        for done, future in enumerate(concurrent.futures.as_completed(futures), 1):
            path, theorems = futures[future]
            output = future.result()
            if output is None:
                timeouts += len(theorems)
                failed += [t for t, _, _ in theorems]
                continue
            if 'object file' in output and 'does not exist' in output:
                modules = ' '.join(['Tactics.Run'] + sorted({a[4] for a in attempts}))
                sys.exit(f'The modules of the claims are not built, run this in {lean_dir} first:\nlake build {modules}')
            printed = {m.group(1): set(filter(None, (a.strip() for a in (m.group(3) or '').split(','))))
                       for m in AXIOMS.finditer(output)}
            error_lines = [int(m.group(1)) for m in ERROR.finditer(output)]
            for theorem, first, last in theorems:
                ok = (theorem in printed and printed[theorem] <= STANDARD_AXIOMS
                      and not any(first <= line <= last for line in error_lines))
                (proved if ok else failed).append(theorem)
            print(f'  {done} of {len(batches)} files, {len(proved)} proved so far', flush=True)
    seconds = time.time() - start
    n = len(attempts)
    print(f'\nProved {len(proved)} of {n} claims ({100 * len(proved) / n:.1f}%)'
          + (f', {timeouts} in files that timed out' if timeouts else '')
          + f'. {seconds:.0f} s with {args.jobs} jobs, {seconds * args.jobs / n:.1f} s of a job per claim.')
    print(f'The tactic applies to {applicable} open claims: about {round(applicable * len(proved) / n)} proofs at this '
          f'rate, a rough estimate from {n} claims.')
    for theorem in sorted(proved)[:30]:
        print('  proved', theorem[:-len('.try')])
    if not args.keep:
        shutil.rmtree(work)
    else:
        print(f'The Lean files are in {work}.')


if __name__ == '__main__':
    main()
