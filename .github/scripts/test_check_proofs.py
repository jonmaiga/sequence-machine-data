#!/usr/bin/env python3
"""Tests of check_proofs.py: python3 .github/scripts/test_check_proofs.py

Each case is a proof file and the rules it must break, none for a file that must pass. Many cases are ways to hide a
command from the script that Lean would run, keep them when a rule changes.
"""

import os
import subprocess
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import check_proofs  # noqa: E402

PATH = 'lean/Proof/A000/A000045.lean'
PROGRAM_PATH = 'lean/Proof/A000/A000045/P2.lean'
FACTS_PATH = 'lean/Proof/A000/A000045/Facts.lean'
HEADER = 'import Prog.A000.A0000\nimport Mathlib.Tactic\n\n'
# A file holds the theorem of its path: the cases that are about something else end with it.
ANCHOR = 'theorem A000045.anchor (n : ℕ) : A000045 n = (Nat.fib n : ℤ) := by simp\n'


class Repo:
    """A repository with the sequence A000045 (programs P1, canonical, and P2) and the undefined A000001."""

    def definition(self, seq):
        return {'A000045': 'def', 'A000001': 'opaque'}.get(seq)

    def exists(self, path):
        return path in ('lean/Prog/A000/A0000.lean', PATH, FACTS_PATH)

    def prog_path(self, seq):
        return f'lean/Prog/{seq[:4]}/{seq[:5]}.lean'

    def prog_block(self, seq, hash_):
        if (seq, hash_) == ('A000045', '2'):
            return '/-! ## A000045.P2\n\n`F(n-1)+F(n-2)`\n-/\n\ndef P2.Spec : Prop := ∀ n, P2.a n = A000045 n\n'
        return None

    def program_exists(self, seq, hash_):
        return (seq, hash_) in (('A000045', '1'), ('A000045', '2'))

    def other_proofs(self, name, checked):
        return []


def rules(text, header=HEADER, path=None):
    """The rules that a file breaks, and the report. Without a path it is the file of the theorem in the text, the
    anchor file for a text without one."""
    path = path or (PROGRAM_PATH if 'A000045.P2.correct' in text and 'A000045.anchor' not in text else PATH)
    report = check_proofs.Report()
    check_proofs.check_file(Repo(), path, header + text, report)
    check_proofs.check_duplicates(Repo(), report, {path})
    return [f.rule for f in report.findings.values() if f.level == 'error'], report


PASS = {
    'anchor': '''
        open SequenceMachineLib

        /-! Helpers first. -/

        local notation "fib" => A000045.P1.a

        private theorem fib_zero : fib 0 = 0 := by
          simp [A000045.P1.a]

        /-- The definition is Mathlib's. -/
        theorem A000045.anchor (n : ℕ) : A000045 n = (Nat.fib n : ℤ) := by
          induction n with
          | zero => simp [fib_zero]
          | succ n ih => omega
        ''',
    'Spec proof': '''
        open Nat in
        theorem A000045.P2.correct : P2.Spec := by
          intro n
          simp [A000045, P2.a]
        ''',
    'helpers in a namespace': '''
        namespace A000045.Proof

        theorem helper (n : ℕ) : 0 ≤ n := Nat.zero_le n

        end A000045.Proof

        theorem A000045.P2.correct : A000045.P2.Spec := fun n => by simp
        ''',
    'continuation lines at the margin': '''
        private theorem rec_thm : ∀ n : ℕ, 0 ≤ n
        | 0 => le_refl _
        | n + 1 => Nat.zero_le _
        termination_by n => n

        private theorem with_where : True := by
          exact aux
        where
          aux : True := trivial
        ''',
    'quotes': '''
        private def f1 (g : ℕ → ℝ) : ℝ := ∑' n, g n
        private def f2 (s : Set ℕ) (g : ℕ → ℕ) : Set ℕ := g ⁻¹' s ∪ g '' s
        private def f3 (xs : List ℕ) (h' : 0 < xs.length) : ℕ := xs[0]'h'
        private def f4 : List Char := ['a', 'b']
        ''',
    'options and open': '''
        open scoped Nat in
        private theorem t1 (n : ℕ) : 0 < n ! := Nat.factorial_pos n

        set_option maxHeartbeats 800000 in
        private theorem t2 : True := by
          open Nat in simp
        ''',
    'words that are keywords only on their own': '''
        private theorem t (l : List ℕ) (h : l.prefix = l) : Matrix.trace (1 : Matrix (Fin 1) (Fin 1) ℤ) = 1 := by
          simp [Matrix.trace]
        ''',
}

# name -> (path, text)
PASS_AT = {
    'facts from the definition': (FACTS_PATH, '''
        open SequenceMachineLib

        local notation "fib" => A000045.P1.a

        private def step (n : ℕ) : ℕ := fib n

        private theorem fib_zero : fib 0 = 0 := by
          simp [A000045.P1.a]

        /-- The first term. -/
        theorem A000045.zero : A000045 0 = 0 := by
          simp [A000045, fib_zero]

        lemma A000045.add_two (n : ℕ) : A000045 (n + 2) = A000045 n + A000045 (n + 1) := by
          simp [A000045, A000045.P1.a]
        '''),
    'facts from the anchor': (FACTS_PATH, '''
        theorem A000045.one : A000045 1 = 1 := by simp [A000045.anchor]
        '''),
    'file that uses facts': (PROGRAM_PATH, '''
        theorem A000045.P2.correct : P2.Spec := fun n => by simp [A000045.add_two]
        '''),
}
FACTS_HEADER = 'import Prog.A000.A0000\nimport Proof.A000.A000045\nimport Proof.A000.A000045.Facts\nimport Mathlib.Tactic\n\n'

# name -> (text, parts of the rules that it must break)
FAIL = {
    'sorry after a bullet': ('private theorem t : 1 = 2 := by\n  .sorry\n', ['No `sorry`']),
    'sorry after a number': ('private def c : ℕ := 1sorry\n', ['No `sorry`']),
    'sorry after a lambda': ('private theorem t : True := by\n  exact λsorry\n', ['No `sorry`']),
    'by_elab': ('private theorem t : True := by_elab do\n  return x\n', ['Nothing that runs code']),
    'run_tac after a bullet': ('private theorem t : True := by\n  .run_tac (pure ())\n', ['Nothing that runs code']),
    'eval%': ('private def c : ℕ := eval% 1\n', ['Nothing that runs code']),
    'IO': ('private def c := IO.Process.run\n', ['Nothing that runs code']),
    'interpolated string': ('private def c := s!"{(by run_tac (pure ()); exact 0 : Nat)}"\n', ['A string is only']),
    'string with an escape': ('private def c : String := "\\q #eval 1 "\n', ['A string is only']),
    'quote in a «» name': ('private def «q"» := 0\n#eval 1\nprivate def «r"» := 0\n', ['`«»`']),
    'quote as a character': ("private def c := '\\\"'\n#eval 1\nprivate def d := '\\\"'\n", ['No `"` after']),
    'raw string': ('private def c := r"\\"\n#eval 1\nprivate def d := "x" -- "\n', ['raw strings']),
    'stray quote before a comment': ("private theorem t : True := by\n  have := ' /- #eval 1 -- -/\n  trivial\n",
                                     ["A `'` is part"]),
    'notation with a quote, then a command in a name': ("private def c (g : ℕ → ℝ) : ℝ := ∑' xrun_cmd, g 0\n",
                                                         ["After a notation that ends in `'`"]),
    'notation with a quote, then a quote': ("private def c (g : ℕ → ℝ) : ℝ := ∑' n' /- #eval 1 -- -/\n",
                                            ["After a notation that ends in `'`"]),
    'comment after a symbol': ('private theorem t (x : ℕ) : x <-- 1\n  = x := rfl\n', ['space before a comment']),
    'comment that Lean does not end': ('/--/ -- -/ private def d : ℕ := 1\n', ['space after the start of a comment']),
    'comment without an end': ('/- private def d : ℕ := 1\n', ['A comment without an end']),
    'string without an end': ('private def c : String := "abc\n#eval 1\n', ['A string without an end']),
    'notation of a symbol and a letter': ('private theorem t : True := by\n  have h : ℕ →oby_elab x := 0\n',
                                          ['Write a space between a symbol and a name']),
    'character that does not show': ('private theorem t : True :=\u200b trivial\n', ['No tabs']),
    'indented command': ('private theorem t : True := trivial\n  def c : ℕ := 1\n', ['A command that is not allowed']),
    'command after open in': ('open Nat in def c : ℕ := 2\n', ['A command that is not allowed']),
    'command after a term': ('private theorem t : True := trivial#eval 1\n', ['start with `#`']),
    'public definition': ('def c : ℕ := 1\n', ['A command that is not allowed']),
    'other command': ('variable (h : False)\n', ['A command that is not allowed']),
    'indented import': ('  import Lean\n', ['A command that is not allowed', 'Nothing that runs code']),
    'open on two lines': ('open Nat\n  Lean Elab\n', ['Nothing that runs code']),
    'other import': ('', ['Import only Mathlib']),
    'instance': ('private instance : Inhabited ℕ := ⟨0⟩\n', ['No instances']),
    'attribute': ('@[simp] private theorem t : True := trivial\n', ['No attributes']),
    'quoted name': ('private def c := `x\n', ['No quoted names']),
    'option': ('set_option debug.skipKernelTC true in\nprivate theorem t : True := trivial\n', ['The only option']),
    'no heartbeat limit': ('set_option maxHeartbeats 0 in\nprivate theorem t : True := trivial\n', ['The only option']),
    'theorem in a namespace': ('namespace A000045\ntheorem P2.correct : P2.Spec := fun n => by simp\nend A000045\n',
                               ['outside any namespace']),
    'theorem with a prefix': ('theorem Foo.A000045.P2.correct : A000045.P2.Spec := fun n => by simp\n',
                              ['outside any namespace']),
    'lemma': ('lemma A000045.P2.correct : A000045.P2.Spec := fun n => by simp\n', ['Write `theorem`']),
    'theorem after a comment on its line': ('/-- doc -/ theorem A000045.anchor (n : ℕ) : A000045 n = 0 := by simp\n',
                                            ['A command that is not allowed']),
    'helper that the release takes for the theorem': (
        "private theorem A000045.P2.correct' (n : ℕ) : A000045.P2.a n = A000045 n := by simp\n",
        ['Give the helper another name']),
    'theorem in a string': ('local notation "theorem A000045.anchor" => 1\n',
                            ['A string is only', 'The release would']),
    'other statement': ('theorem A000045.P2.correct : True := trivial\n', ['The statement of a `correct` theorem']),
    'program that is gone': ('theorem A000045.P9.correct : A000045.P9.Spec := fun n => by simp\n',
                             ['The program is not in Prog', 'names a program']),
    'program that is gone, in a comment': ('/-- Replaces the proof of A000045.P9. -/\nprivate theorem t : True := '
                                           'trivial\n', ['names a program']),
    'anchor of an undefined sequence': ('theorem A000001.anchor (n : ℕ) : A000001 n = 0 := by simp\n', ['opaque']),
    'anchor about nothing': ('theorem A000045.anchor : True := trivial\n', ['binders and a claim']),
    'theorem twice': ('theorem A000045.P2.correct : P2.Spec := fun n => by simp\n'
                      'theorem A000045.P2.correct : P2.Spec := fun n => by simp\n', ['twice in this one']),
    'Spec proof in the file of the anchor': (ANCHOR + 'theorem A000045.P2.correct : P2.Spec := fun n => by simp\n',
                                             ['holds one theorem']),
    'file without the theorem of its path': ('private theorem t : True := trivial\n', ['does not have the theorem']),
    'import of the proof of a program': ('', ['Do not import the proof of a program']),
}
# name -> (path, text, parts of the rules that it must break)
FAIL_AT = {
    'anchor in the file of a program': (PROGRAM_PATH, ANCHOR + 'theorem A000045.P2.correct : P2.Spec := fun n => by simp\n',
                                        ['holds one theorem']),
    'proof of another program': (PROGRAM_PATH, 'theorem A000045.P1.correct : P1.Spec := fun n => by simp\n',
                                 ['holds one theorem']),
    'anchor of another sequence': ('lean/Proof/A000/A000046.lean', ANCHOR, ['holds one theorem']),
    'public helper of an anchor file': (PATH, 'namespace A000045.Anchor\ntheorem helper : True := trivial\n'
                                              'end A000045.Anchor\n' + ANCHOR, ['helpers of an anchor file']),
    'fact that names a program': (FACTS_PATH, 'theorem A000045.eq (n : ℕ) : A000045 n = A000045.P1.a n := by simp\n',
                                  ['names no program']),
    'fact behind a local notation': (FACTS_PATH, 'local notation "fib" => A000045.P1.a\n'
                                                 'theorem A000045.eq (n : ℕ) : A000045 n = fib n := by simp\n',
                                     ['no local notation']),
    'fact behind a private definition': (FACTS_PATH, 'private def step (n : ℕ) : ℤ := A000045.P1.a n\n'
                                                     'theorem A000045.eq (n : ℕ) : A000045 n = step n := by simp\n',
                                         ['no private definition']),
    'fact of another sequence': (FACTS_PATH, 'theorem A000046.zero : A000046 0 = 0 := by simp\n',
                                 ['a fact of its sequence']),
    'fact in a namespace': (FACTS_PATH, 'namespace A000045\ntheorem zero : A000045 0 = 0 := by simp\nend A000045\n',
                            ['a fact of its sequence', 'has no fact']),
    'fact about nothing': (FACTS_PATH, 'theorem A000045.truth : True := trivial\n', ['is about its sequence']),
    'anchor in a facts file': (FACTS_PATH, ANCHOR, ['holds facts', 'has no fact']),
    'facts file without a fact': (FACTS_PATH, 'private theorem t : True := trivial\n', ['has no fact']),
}


class CheckProofs(unittest.TestCase):
    def test_pass(self):
        for name, text in PASS.items():
            with self.subTest(name):
                text = text.replace('\n        ', '\n')
                self.assertEqual(rules(text if 'theorem A000045.' in text else text + ANCHOR)[0], [])
        for name, (path, text) in PASS_AT.items():
            with self.subTest(name):
                self.assertEqual(rules(text.replace('\n        ', '\n'), FACTS_HEADER, path)[0], [])

    def test_fail(self):
        headers = {'other import': 'import Lean.Elab\n\n',
                   'import of the proof of a program': HEADER.rstrip('\n') + '\nimport Proof.A000.A000045.P2\n\n'}
        cases = [(name, None, text, expected) for name, (text, expected) in FAIL.items()]
        cases += [(name, path, text, expected) for name, (path, text, expected) in FAIL_AT.items()]
        for name, path, text, expected in cases:
            with self.subTest(name):
                found = rules(text, headers.get(name, HEADER), path)[0]
                for part in expected:
                    self.assertTrue(any(part in rule for rule in found), f'no rule with {part!r} in {found}')

    def test_theorems(self):
        report = rules(PASS['anchor'].replace('\n        ', '\n'))[1]
        self.assertEqual([(t.name, t.kind, t.program) for t in report.theorems], [('A000045.anchor', 'anchor', '')])
        self.assertEqual(report.theorems[0].statement, '(n : ℕ) : A000045 n = (Nat.fib n : ℤ)')
        report = rules(PASS['Spec proof'].replace('\n        ', '\n'))[1]
        self.assertEqual([(t.name, t.kind, t.program) for t in report.theorems],
                         [('A000045.P2.correct', 'spec', 'F(n-1)+F(n-2)')])
        self.assertEqual(check_proofs.Source(PROGRAM_PATH, '', report).module, 'Proof.A000.A000045.P2')
        report = rules(PASS_AT['facts from the definition'][1].replace('\n        ', '\n'), HEADER, FACTS_PATH)[1]
        self.assertEqual([name for _, _, name in report.facts], ['A000045.zero', 'A000045.add_two'])
        self.assertEqual(report.theorems, [])
        self.assertEqual(check_proofs.Source(FACTS_PATH, '', report).module, 'Proof.A000.A000045.Facts')

    def test_names_as_lean_reads_them(self):
        names = [m.group(1) for m in check_proofs.LEXEME.finditer("x.sorry .sorry 0open 1e5end h.1.le ℝ≥0by_elab")
                 if m.group(1)]
        self.assertEqual(names, ['x.sorry', 'sorry', 'open', 'end', 'h', 'le', 'ℝ', 'by_elab'])


class Git(unittest.TestCase):
    """What check_proofs.py reads from Git, in a small repository: a base commit and a head commit."""

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = self.tmp.name
        self.git('init', '--quiet')
        self.write('lean/Proof/A000/A000001.lean', 'theorem A000001.anchor : True := trivial\nprivate theorem a : True := trivial\n')
        self.write('lean/Proof/A000/A000001/P1.lean', 'theorem A000001.P1.correct : True := by trivial\n')
        self.write('lean/Proof/A000/A000002.lean', 'theorem A000002.anchor : True := trivial\n')
        self.write('lean/contributors.tsv', '# file, login, id, pull request, date, theorems\n'
                   'Proof/A000/A000001.lean\tbob\t2\t\t2026-12-12\tA000001.anchor\n'
                   'Proof/A000/A000001/P1.lean\talice\t1\t15\t2026-12-12\tA000001.P1.correct\n')
        self.write('lean/Prog/A000/A0000.lean', 'the programs\n')
        self.write('README.md', 'read me\n')
        self.base = self.commit('base')

    def tearDown(self):
        self.tmp.cleanup()

    def git(self, *args):
        return subprocess.run(['git', '-C', self.root, '-c', 'user.name=test', '-c', 'user.email=test@example.invalid', *args],
                              capture_output=True, text=True, check=True).stdout.strip()

    def write(self, path, text):
        full = os.path.join(self.root, path)
        os.makedirs(os.path.dirname(full), exist_ok=True)
        with open(full, 'wb') as f:
            f.write(text if isinstance(text, bytes) else text.encode('utf-8'))

    def commit(self, message):
        self.git('add', '-A')
        self.git('commit', '--quiet', '-m', message)
        return self.git('rev-parse', 'HEAD')

    def test_changed_files(self):
        self.write('lean/Proof/A000/A000001.lean', 'theorem A000001.anchor : True := trivial\nprivate theorem b : True := trivial\n')
        self.write('lean/Proof/A000/A000001/P1.lean', 'theorem A000001.P1.correct : True := trivial\n')
        self.write('lean/Proof/A000/A000003.lean', 'theorem A000003.anchor : True := trivial -- ℕ\n')
        self.write('lean/Proof/A000/A000004.lean', b'\xff\xfe not text')
        self.write('lean/Proof/A000/A000003/Notes.lean', 'private theorem t : True := trivial\n')
        self.write('lean/Proof/A000/A000003/Facts.lean', 'theorem A000003.zero : A000003 0 = 0 := trivial\n')
        self.write('README.md', 'changed\n')
        os.remove(os.path.join(self.root, 'lean/Proof/A000/A000002.lean'))
        head = self.commit('head')
        # The working tree is the base again: the files are read from the head revision.
        self.git('checkout', '--quiet', self.base)
        report = check_proofs.Report()
        files = check_proofs.changed_files(check_proofs.Repo(self.root, head), self.base, head, report)
        self.assertEqual(files, [('lean/Proof/A000/A000001.lean', 'theorem A000001.anchor : True := trivial\n'
                                  'private theorem b : True := trivial\n'),
                                 ('lean/Proof/A000/A000001/P1.lean', 'theorem A000001.P1.correct : True := trivial\n'),
                                 ('lean/Proof/A000/A000003.lean', 'theorem A000003.anchor : True := trivial -- ℕ\n'),
                                 ('lean/Proof/A000/A000003/Facts.lean', 'theorem A000003.zero : A000003 0 = 0 := trivial\n')])
        changed = 'Changes a proof file that is not one of the author of the pull request in lean/contributors.tsv'
        found = sorted((f.path, f.level, f.rule.split(',')[0]) for f in report.findings.values())
        self.assertEqual(found, [
            ('README.md', 'error', 'Change only proof files'),
            ('lean/Proof/A000/A000001.lean', 'warning', changed),
            ('lean/Proof/A000/A000001/P1.lean', 'warning', changed),
            ('lean/Proof/A000/A000002.lean', 'error', 'Do not delete proof files'),
            ('lean/Proof/A000/A000003/Notes.lean', 'error', 'Change only proof files'),
            ('lean/Proof/A000/A000004.lean', 'error', 'The file is not UTF-8')])
        # The author of the pull request may change the files that the ledger of the base lists for them.
        for author, warned in (('alice', ['lean/Proof/A000/A000001.lean']), ('bob', ['lean/Proof/A000/A000001/P1.lean']),
                               ('carol', ['lean/Proof/A000/A000001.lean', 'lean/Proof/A000/A000001/P1.lean'])):
            report = check_proofs.Report()
            check_proofs.changed_files(check_proofs.Repo(self.root, head), self.base, head, report, author)
            self.assertEqual(sorted(f.path for f in report.findings.values() if f.rule == changed), warned)

    def test_repo_reads(self):
        self.write('lean/Proof/A000/A000003.lean', 'theorem A000003.anchor : True := trivial\n')
        self.write('lean/Prog/A000/A0001.lean', 'more programs\nof the head\n')
        head = self.commit('head')
        self.git('checkout', '--quiet', self.base)
        repo = check_proofs.Repo(self.root, head)
        self.assertEqual(repo.blobs(head, ['lean/Prog/A000/A0001.lean', 'lean/no/such.lean', 'README.md']),
                         {'lean/Prog/A000/A0001.lean': b'more programs\nof the head\n', 'lean/no/such.lean': None, 'README.md': b'read me\n'})
        self.assertEqual(repo.blobs(head, []), {})
        # From the working tree, else from the head revision.
        repo.load(['lean/Prog/A000/A0000.lean', 'lean/Prog/A000/A0001.lean', 'lean/Prog/A000/A0009.lean'])
        self.assertEqual(sorted(repo.loaded), ['lean/Prog/A000/A0001.lean', 'lean/Prog/A000/A0009.lean'])
        self.assertEqual(repo.read('lean/Prog/A000/A0000.lean'), 'the programs\n')
        self.assertEqual(repo.read('lean/Prog/A000/A0001.lean'), 'more programs\nof the head\n')
        self.assertIsNone(repo.read('lean/Prog/A000/A0009.lean'))
        self.assertIsNone(repo.read('lean/Prog/A000/A0008.lean'))
        self.assertTrue(repo.exists('lean/Prog/A000/A0000.lean'))
        self.assertTrue(repo.exists('lean/Proof/A000/A000003.lean'))
        self.assertFalse(repo.exists('lean/Proof/A000/A000009.lean'))


if __name__ == '__main__':
    unittest.main()
