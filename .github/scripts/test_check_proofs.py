#!/usr/bin/env python3
"""Tests of check_proofs.py: python3 .github/scripts/test_check_proofs.py

Each case is a proof file and the rules it must break, none for a file that must pass. Many cases are ways to hide a
command from the script that Lean would run, keep them when a rule changes. A case is the file of its first `correct`
or `anchor` theorem unless it names another path, the file of the anchor of A000045 without one.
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
REFUTED_PATH = 'lean/Refuted/A000/A000045/P2.lean'
LEMMA_PATH = 'lean/Tactics/Lib/Windows.lean'
HEADER = 'import Prog.A000.A0000\nimport Mathlib.Tactic\n\n'
# A file holds the theorem of its path: the cases that are about something else end with it.
ANCHOR = 'theorem A000045.anchor (n : ℕ) : A000045 n = (Nat.fib n : ℤ) := by simp\n'


class Repo:
    """A repository with the sequence A000045 (programs P1, canonical, P2 and P3, which a tactic proves) and the
    undefined A000001."""

    offsets = {'A000045': 0}

    def definition(self, seq):
        return {'A000045': 'def', 'A000001': 'opaque'}.get(seq)

    def exists(self, path):
        return path in ('lean/Prog/A000/A0000.lean', PATH, FACTS_PATH, LEMMA_PATH, 'lean/SequenceMachineLib/Real.lean')

    def prog_path(self, seq):
        return f'lean/Prog/{seq[:4]}/{seq[:5]}.lean'

    def prog_block(self, seq, hash_):
        if seq != 'A000045' or hash_ not in ('2', '3'):
            return None
        block = f'/-! ## A000045.P{hash_}\n\n`F(n-1)+F(n-2)`\n-/\n\ndef P{hash_}.Spec : Prop := ∀ n, P{hash_}.a n = A000045 n\n'
        return block + ('\ntheorem P3.correct : P3.Spec := by\n  simp\n' if hash_ == '3' else '')

    def program_exists(self, seq, hash_):
        return seq == 'A000045' and hash_ in ('1', '2', '3')

    def other_proofs(self, name, checked):
        return []


def rules(text, path=None):
    """The rules that a file with this text after the header breaks, and the report. Without a path it is the file
    of the first theorem that the release finds in the text, the anchor file for a text without one."""
    text = text.replace('\n        ', '\n')
    if path is None:
        m = check_proofs.RELEASE_THEOREM.search(check_proofs.strip(text)[1])
        path = check_proofs.proof_path(*m.groups()) if m else PATH
    report = check_proofs.Report()
    check_proofs.check_file(Repo(), path, HEADER + text, report)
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
    'hint as a name': '''
        private theorem t (n : ℕ) (hint : 0 < n) : 0 < n := by
          first | exact hint | omega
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
        import Proof.A000.A000045

        theorem A000045.one : A000045 1 = 1 := by simp [A000045.anchor]
        '''),
    'file that uses facts': (PROGRAM_PATH, '''
        import Proof.A000.A000045.Facts

        theorem A000045.P2.correct : P2.Spec := fun n => by simp [A000045.add_two]
        '''),
}

# name -> (text, parts of the rules that it must break), or (text, parts, path)
FAIL = {
    'sorry after a bullet': ('private theorem t : 1 = 2 := by\n  .sorry\n', ['No `sorry`']),
    'sorry after a number': ('private def c : ℕ := 1sorry\n', ['No `sorry`']),
    'sorry after a lambda': ('private theorem t : True := by\n  exact λsorry\n', ['No `sorry`']),
    'exact? as a fallback': ('private theorem t : True := by\n  first | trivial | exact?\n', ['No search tactic']),
    'apply?': ('private theorem t : True := by\n  apply?\n', ['No search tactic']),
    'rw? after a bullet': ('private theorem t (n : ℕ) : n + 0 = n := by\n  .rw?\n', ['No search tactic']),
    'rw_search': ('private theorem t (n : ℕ) : n + 0 = n := by\n  rw_search\n', ['No search tactic']),
    'observe': ('private theorem t : True := by\n  observe h : True\n  exact h\n', ['No search tactic']),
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
    'other import': ('import Lean.Elab\n', ['Import only Mathlib']),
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
    'program that is gone': ('theorem A000045.P2.correct : P2.Spec := fun n => by simp [A000045.P9.a]\n',
                             ['names a program']),
    'program that is gone, in a comment': ('/-- Replaces the proof of A000045.P9. -/\nprivate theorem t : True := '
                                           'trivial\n', ['names a program']),
    'anchor of an undefined sequence': ('theorem A000001.anchor (n : ℕ) : A000001 n = 0 := by simp\n', ['opaque']),
    'anchor about nothing': ('theorem A000045.anchor : True := trivial\n', ['binders and a claim']),
    'theorem twice': ('theorem A000045.P2.correct : P2.Spec := fun n => by simp\n'
                      'theorem A000045.P2.correct : P2.Spec := fun n => by simp\n', ['twice in this one']),
    'Spec proof in the file of the anchor': (ANCHOR + 'theorem A000045.P2.correct : P2.Spec := fun n => by simp\n',
                                             ['holds one theorem']),
    'file without the theorem of its path': ('private theorem t : True := trivial\n', ['does not have the theorem']),
    'import of the proof of a program': ('import Proof.A000.A000045.P2\n', ['Do not import the proof of a program']),
    'anchor in the file of a program': (ANCHOR + 'theorem A000045.P2.correct : P2.Spec := fun n => by simp\n',
                                        ['holds one theorem'], PROGRAM_PATH),
    'proof of another program': ('theorem A000045.P1.correct : P1.Spec := fun n => by simp\n', ['holds one theorem'],
                                 PROGRAM_PATH),
    'anchor of another sequence': (ANCHOR, ['holds one theorem'], 'lean/Proof/A000/A000046.lean'),
    'public helper of an anchor file': ('namespace A000045.Anchor\ntheorem helper : True := trivial\n'
                                        'end A000045.Anchor\n' + ANCHOR, ['helpers of an anchor file']),
    'fact that names a program': ('theorem A000045.eq (n : ℕ) : A000045 n = A000045.P1.a n := by simp\n',
                                  ['names no program'], FACTS_PATH),
    'fact behind a local notation': ('local notation "fib" => A000045.P1.a\n'
                                     'theorem A000045.eq (n : ℕ) : A000045 n = fib n := by simp\n',
                                     ['no local notation'], FACTS_PATH),
    'fact behind a private definition': ('private def step (n : ℕ) : ℤ := A000045.P1.a n\n'
                                         'theorem A000045.eq (n : ℕ) : A000045 n = step n := by simp\n',
                                         ['no private definition'], FACTS_PATH),
    'fact of another sequence': ('theorem A000046.zero : A000046 0 = 0 := by simp\n', ['a fact of its sequence'],
                                 FACTS_PATH),
    'fact in a namespace': ('namespace A000045\ntheorem zero : A000045 0 = 0 := by simp\nend A000045\n',
                            ['a fact of its sequence', 'has no fact'], FACTS_PATH),
    'fact about nothing': ('theorem A000045.truth : True := trivial\n', ['is about its sequence'], FACTS_PATH),
    'anchor in a facts file': (ANCHOR, ['holds facts', 'has no fact'], FACTS_PATH),
    'facts file without a fact': ('private theorem t : True := trivial\n', ['has no fact'], FACTS_PATH),
}


# A lemma file of tactics, and what it cannot have: name -> (text, parts of the rules that it must break).
LEMMAS = '''import Mathlib.Tactic
import SequenceMachineLib.Real
import Tactics.Lib.Windows

/-! What the lemmas are about. -/

open Finset

namespace Tactics.Lib.Windows

local notation "ℚs" => ℕ → ℚ

private def step (n : ℕ) : ℕ := n + 1

/-- A definition that the scripts use. -/
def P (D : ℕ) (f : ℚs) : Prop := ∃ s : Set ℚs, s.encard ≤ D ∧ f ∈ s

noncomputable def half : ℝ := 1 / 2

abbrev Pol := List (ℕ × ℚ)

theorem P.zero (f : ℚs) (h : P 0 f) : P 1 f := by
  obtain ⟨s, hs, hf⟩ := h
  exact ⟨s, hs.trans (by simp), hf⟩

set_option maxHeartbeats 800000 in
private lemma anchor : step 0 = 1 := rfl

end Tactics.Lib.Windows
'''
LEMMAS_FAIL = {
    'nothing else of Mathlib': ('import Mathlib\n', ['A lemma file imports only']),
    'no module of Mathlib': ('import Mathlib.Data.Nat.Log\n', ['A lemma file imports only']),
    'no sequences': ('import Seq.B000.C000\n', ['A lemma file imports only']),
    'no programs': ('import Prog.A000.A0000\n', ['A lemma file imports only']),
    'no proofs': ('import Proof.A000.A000045\n', ['A lemma file imports only']),
    'no functions of the project': ('import Tactics.Run\n', ['A lemma file imports only']),
    'import that is not there': ('import Tactics.Lib.Other\n', ['The imported module does not exist']),
    'theorem outside its namespace': ('theorem t : True := trivial\n', ['in the namespace of the file']),
    'definition outside its namespace': ('def c : ℕ := 1\n', ['in the namespace of the file']),
    'namespace of another file': ('namespace Tactics.Lib.Window\ntheorem t : True := trivial\nend Tactics.Lib.Window\n',
                                  ['in the namespace of the file']),
    'theorem of a program': ('theorem A000045.P2.correct : True := trivial\n', ['in the namespace of the file']),
    'attribute': ('namespace Tactics.Lib.Windows\n@[simp] theorem t : True := trivial\nend Tactics.Lib.Windows\n',
                  ['No attributes']),
    'instance': ('instance : Inhabited ℕ := ⟨0⟩\n', ['No instances']),
    'macro': ('macro "foo" : tactic => `(tactic| rfl)\n', ['No macros']),
    'sorry': ('namespace Tactics.Lib.Windows\ntheorem t : 1 = 2 := sorry\nend Tactics.Lib.Windows\n', ['No `sorry`']),
    'notation for other files': ('notation "foo" => 1\n', ['A command that is not allowed']),
    'commands at the margin': ('variable (n : ℕ)\n', ['A command that is not allowed']),
}


class CheckProofs(unittest.TestCase):
    def test_pass(self):
        for name, text in PASS.items():
            with self.subTest(name):
                self.assertEqual(rules(text if 'theorem A000045.' in text else text + ANCHOR)[0], [])
        for name, (path, text) in PASS_AT.items():
            with self.subTest(name):
                self.assertEqual(rules(text, path)[0], [])

    def test_fail(self):
        for name, (text, expected, *path) in FAIL.items():
            with self.subTest(name):
                found = rules(text, *path)[0]
                for part in expected:
                    self.assertTrue(any(part in rule for rule in found), f'no rule with {part!r} in {found}')

    def test_lemmas(self):
        def found(text):
            report = check_proofs.Report()
            check_proofs.check_file(Repo(), LEMMA_PATH, text, report)
            self.assertEqual((report.theorems, report.facts), ([], []))
            return [(f.level, f.rule) for f in report.findings.values()]
        self.assertEqual(found(LEMMAS), [])
        for name, (text, expected) in LEMMAS_FAIL.items():
            with self.subTest(name):
                for part in expected:
                    self.assertTrue(any(level == 'error' and part in rule for level, rule in found(text)),
                                    f'no rule with {part!r} in {found(text)}')
        # A lemma file is for tactics: a proof file does not import one.
        self.assertIn('Import only Mathlib, Batteries and the modules of this repository',
                      rules('import Tactics.Lib.Windows\n' + ANCHOR)[0])

    def test_theorems(self):
        report = rules(PASS['anchor'])[1]
        self.assertEqual([(t.name, t.kind, t.program) for t in report.theorems], [('A000045.anchor', 'anchor', '')])
        self.assertEqual(report.theorems[0].statement, '(n : ℕ) : A000045 n = (Nat.fib n : ℤ)')
        report = rules(PASS['Spec proof'])[1]
        self.assertEqual([(t.name, t.kind, t.program) for t in report.theorems],
                         [('A000045.P2.correct', 'spec', 'F(n-1)+F(n-2)')])
        self.assertEqual(check_proofs.Source(PROGRAM_PATH, '', report).theorem, 'A000045.P2.correct')
        report = rules(PASS_AT['facts from the definition'][1], FACTS_PATH)[1]
        self.assertEqual([name for _, _, name in report.facts], ['A000045.zero', 'A000045.add_two'])
        self.assertEqual(report.theorems, [])
        self.assertIsNone(check_proofs.Source(FACTS_PATH, '', report).theorem)

    def test_opened_sequences(self):
        def notices(text, path=PROGRAM_PATH):
            return [f.detail for f in rules(text, path)[1].findings.values() if f.level == 'notice']
        proof = 'theorem A000045.P2.correct : P2.Spec := by\n  intro n\n  {}\n'
        # The definition, a program or both of another sequence: one notice for the file.
        self.assertEqual(notices(proof.format('simp [A000045, A000001, P2.a]')), ['`A000001`'])
        self.assertEqual(notices(proof.format('simp only [P2.a,\n    A000001]\n  rw [← A000002]')), ['`A000001`, `A000002`'])
        self.assertEqual(notices(proof.format('unfold A000045 A000001\n  nth_rewrite 2 [A000003]')), ['`A000001`, `A000003`'])
        self.assertEqual(notices(proof.format('simp (config := {}) [A000001.P1.a]')), ['`A000001`'])
        # Its own sequence, the facts and the anchors of others, names in a statement or a comment: none.
        self.assertEqual(notices(proof.format('simp [A000045, A000045.P1.a, A000001.anchor, A000002.add_two]')), [])
        self.assertEqual(notices(proof.format('have h : A000001 0 = A000001 0 := rfl -- simp [A000001]\n  simp')), [])
        self.assertEqual(notices(PASS_AT['facts from the definition'][1], FACTS_PATH), [])
        # Advice, not a problem of the file.
        self.assertEqual(rules(proof.format('simp [A000001]'))[0], [])

    def test_anchor_form(self):
        def form(statement, offset=0, opens=()):
            return check_proofs.anchor_form('A000045', statement, offset, opens)
        for statement in (
                '(n : ℕ) : A000045 n = (Nat.fib n : ℤ)',
                '(n : ℕ) : (A000045 n : ℚ) = (2 : ℚ) ^ (A000040 (n + 1) : ℤ) - 1',
                '(n : ℕ) : A000045 n = if n = 0 ∨ n = 1 then n else ∑ d ∈ n.divisors with d.Prime, (d : ℤ) ^ 2',
                '(n : ℕ) : A000045 n = (Nat.digits 2 n).sum',
                '(n : ℕ) : A000045 n = (∑ i : Fin n, (i : ℕ) : ℤ)',
                '(n : ℕ) : A000045 n = (Nat.fib n:ℤ) + 1',
                ': A000045 0 = 0 ∧ A000045 1 = 1 ∧ ∀ n, A000045 (n + 2) = A000045 n + A000045 (n + 1)'):
            with self.subTest(statement):
                self.assertEqual(form(statement), '')
        for statement in ('(n : ℕ) (hn : 1 ≤ n) : A000045 n = 1', '(m : ℕ) (h : 0 < m) : A000045 m = 1',
                          '(n : ℕ) (hn : n ≥ 1) : A000045 n = 1', '(n : ℕ) : A000045 (n+1) = 1',
                          ': A000045 1 = 3 ∧ A000045 2 = (-4) ∧ ∀ n, 1 ≤ n → A000045 (n + 2) = 2 * A000045 (n + 1) - n'):
            with self.subTest(statement):
                self.assertEqual(form(statement, 1), '')
                self.assertIn('nothing about the terms before n = 1', form(statement, 0))
        # Lean accepts these and all but a few are true for every sequence.
        for statement, why in (
                ('(n : ℕ) : A000045 n = A000045 n', 'on both sides'),
                ('(n : ℕ) (hn : n < 0) : A000045 n = 7', 'no equation'),
                ('(n : ℕ) (h : A000045 n = 7) : A000045 n = 7', 'no equation'),
                ('{A000045 : ℕ → Fin 1} (n : ℕ) : A000045 n = 0', 'no equation'),
                ('(n : ℕ) : ∃ k : ℤ, A000045 n = k', 'no equation'),
                ('(n : ℕ) : 0 ≤ A000045 n', 'no equation'),
                ('(n : ℕ) : (A000045 n : ZMod 1) = 0', 'no equation'),
                ('(n : ℕ) : A000045 n = 0 ∨ 0 = 0', 'it has `∨`'),
                ('(n : ℕ) : A000045 n = ∑ i ∈ Finset.range n, 1 ∨ True', 'it has `∨`'),
                ('(n : ℕ) : A000045 n = if n = 0 then 1 else 2 ∨ True', 'it has `∨`'),
                ('(n : ℕ) : A000045 n = 0 ∈ Set.univ', 'it has `∈`'),
                ('(n : ℕ) : A000045 n = 0 || true', 'it has `|`'),
                ('(n : ℕ) : A000045 n = 0 |> fun _ => True', 'it has `|`'),
                ('(n : ℕ) : A000045 n = 0 ^^ true', 'it has `^`'),
                ('(n : ℕ) : A000045 n = 0) ∨ (0 = 0', 'brackets'),
                ('(n : ℕ) : A000045 n = (0 : ZMod 1)', 'the type of its right side'),
                ('(n : ℕ) : A000045 n = (0 : ZMod 1) + (0 : ℤ)', 'the type of its right side'),
                ('(n : ℕ) : A000045 n = ZMod.cast 3', 'the type of its right side'),
                ('(n : ℕ) : A000045 n = (by exact 0)', 'it has `by`'),
                ('(n : ℕ) : A000045 n = A000040.P1.a n', 'a program'),
                ('(n : ℕ) : A000045 n = P1.a n', 'a program'),
                (': A000045 0 = 0 ∧ ∀ n, A000045 (n + 2) = A000045 n + A000045 (n + 1)', 'its first values'),
                (': A000045 0 = 0 ∧ A000045 2 = 1 ∧ ∀ n, A000045 (n + 2) = A000045 n', 'its first values'),
                (': A000045 0 = 0 ∧ ∀ n, A000045 (n + 1) = A000045 (n + 1)', 'on both sides'),
                (': A000045 0 = 0 ∧ ∀ n, A000045 (n + 1) = ∑ n ∈ Finset.range 9, A000045 n', 'more than arithmetic')):
            with self.subTest(statement):
                self.assertIn(why, form(statement))
        # With a program open, `a n` is the program itself.
        for line in ('open A000045.P1', 'open Nat A000045 in', 'open A000045.P1 renaming a → f'):
            self.assertIn('short names', form('(n : ℕ) : A000045 n = a n', 0, [line]))
        self.assertEqual(form('(n : ℕ) : A000045 n = 1', 0, ['open Nat', 'open A000045.Anchor in']), '')

    def test_unusual_anchor(self):
        theorem = 'theorem A000045.anchor (n : ℕ) : A000045 n = {} := by simp\n'
        for right, unusual in (('0', False), ('A000045 n', True)):
            errors, report = rules(theorem.format(right))
            self.assertEqual(errors, [])
            self.assertEqual([f.level for f in report.findings.values()], ['warning'] if unusual else [])
            self.assertEqual([bool(t.unusual) for t in report.theorems], [unusual])
        self.assertTrue(rules('open A000045.P1\n' + theorem.format('a n'))[1].theorems[0].unusual)
        # The summary has them first.
        theorems = [check_proofs.Theorem('', 1, name, 'anchor', '(n : ℕ) : ' + name, unusual=unusual)
                    for name, unusual in (('usual', ''), ('unusual', 'why'))]
        summary = check_proofs.summarize('', [], theorems)
        self.assertLess(summary.index('theorem unusual'), summary.index('theorem usual'))

    def test_outdated(self):
        # P9 is gone and P3 has a proof in Prog. The file can name other programs that are gone, it is not built.
        for hash_, rule in (('9', 'The claim is not in Prog'), ('3', 'The release already proves')):
            theorem = f'theorem A000045.P{hash_}.correct : A000045.P{hash_}.Spec := fun n => by {{}} [A000045.P8.a]\n'
            errors, report = rules(theorem.format('simp'))
            self.assertEqual(errors, [])
            self.assertEqual([(f.level, f.rule.startswith(rule)) for f in report.findings.values()], [('warning', True)])
            self.assertEqual((report.outdated, report.theorems), ({check_proofs.proof_path('A000045', hash_)}, []))
            # What no file may have stays an error, and the theorem in another file too.
            self.assertEqual(rules(theorem.format('sorry'))[0], ['No `sorry` or `admit`'])
            self.assertIn(check_proofs.ONE_THEOREM, rules(theorem.format('simp'), PROGRAM_PATH)[0])

    def test_refutations(self):
        refutation = '-- n = 811\ntheorem A000045.P2.incorrect : {} := by\n  intro h\n  simpa [P2.a, A000001] using h 811\n'
        errors, report = rules(refutation.format('¬ A000045.P2.Spec'), REFUTED_PATH)
        self.assertEqual(errors, [])
        self.assertEqual([(t.name, t.kind, t.program) for t in report.theorems],
                         [('A000045.P2.incorrect', 'refuted', 'F(n-1)+F(n-2)')])
        # No notice either: it is checked once, so it may open what it likes.
        self.assertEqual(report.findings, {})
        self.assertEqual(check_proofs.Source(REFUTED_PATH, '', report).theorem, 'A000045.P2.incorrect')
        summary = check_proofs.summarize('', [], report.theorems)
        self.assertIn('### Refutations: proofs that a program is wrong', summary)
        self.assertIn('| `A000045.P2.incorrect` | `F(n-1)+F(n-2)` |', summary)
        # The statement as Lean reads it in the namespaces of the theorem.
        for statement in ('¬ P2.Spec', '¬Spec', '¬  A000045.P2.Spec'):
            self.assertEqual(rules(refutation.format(statement), REFUTED_PATH)[0], [], statement)
        # Where the program fails is for the site: a notice without it.
        without = rules('theorem A000045.P2.incorrect : ¬ Spec := fun h => by simpa using h 1\n', REFUTED_PATH)[1]
        self.assertEqual([(f.level, f.rule.split(',')[0]) for f in without.findings.values()],
                         [('notice', 'No comment line `-- n = <index>`')])
        self.assertEqual(len(without.theorems), 1)

        # The Spec itself, an implication, a double negation, the Spec of another program, binders.
        for statement in (': A000045.P2.Spec', ': A000045.P2.Spec → False', ': ¬ ¬ A000045.P2.Spec', ': ¬ A000045.P1.Spec',
                          '(h : False) : ¬ A000045.P2.Spec'):
            with self.subTest(statement):
                found = rules(refutation.replace(': {}', statement), REFUTED_PATH)[0]
                self.assertTrue(any('negation of the `Spec`' in rule for rule in found), found)
        placed = {
            'in a proof file': (refutation.format('¬ Spec'), ['goes in a file of lean/Refuted'], PROGRAM_PATH),
            'of another program': (refutation.format('¬ Spec').replace('P2.incorrect', 'P1.incorrect'),
                                   ['A proof file holds one theorem']),
            'a correct theorem': ('theorem A000045.P2.correct : P2.Spec := fun n => by simp\n', ['holds one theorem']),
            'no theorem': ('private theorem t : True := trivial\n', ['does not have the theorem']),
            'lemma': (refutation.format('¬ Spec').replace('theorem', 'lemma'), ['Write `theorem`']),
            'in a namespace': ('namespace A000045\ntheorem P2.incorrect : ¬ P2.Spec := fun h => by simpa using h 1\n'
                               'end A000045\n', ['outside any namespace']),
            'without its sequence': ('theorem P2.incorrect : ¬ A000045.P2.Spec := fun h => by simpa using h 1\n',
                                     ['Name the sequence']),
            'helper that the check takes for the theorem': (
                "private theorem A000045.P2.incorrect' : True := trivial\n" + refutation.format('¬ Spec'),
                ['Give the helper another name']),
            'theorem in a string': ('local notation "theorem A000045.P2.incorrect" => 1\n' + refutation.format('¬ Spec'),
                                    ['The release would']),
            'sorry': ('theorem A000045.P2.incorrect : ¬ Spec := sorry\n', ['No `sorry` or `admit`']),
            'program that is gone': (refutation.format('¬ Spec').replace('P2', 'P9'), ['The claim is not in Prog'],
                                     'lean/Refuted/A000/A000045/P9.lean'),
            'claim with a proof': (refutation.format('¬ Spec').replace('P2', 'P3'), ['The claim has a proof'],
                                   'lean/Refuted/A000/A000045/P3.lean'),
            'import of a refutation': ('import Refuted.A000.A000045.P3\n' + refutation.format('¬ Spec'), ['Import only']),
        }
        for name, (text, expected, *path) in placed.items():
            with self.subTest(name):
                found = rules(text, *(path or [REFUTED_PATH]))[0]
                for part in expected:
                    self.assertTrue(any(part in rule for rule in found), f'no rule with {part!r} in {found}')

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
        self.git('commit', '--quiet', '--allow-empty', '-m', message)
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
            ('README.md', 'error', 'Change only proof files and tactics'),
            ('lean/Proof/A000/A000001.lean', 'warning', changed),
            ('lean/Proof/A000/A000001/P1.lean', 'warning', changed),
            ('lean/Proof/A000/A000002.lean', 'error', 'Do not delete proof files'),
            ('lean/Proof/A000/A000003/Notes.lean', 'error', 'Change only proof files and tactics'),
            ('lean/Proof/A000/A000004.lean', 'error', 'The file is not UTF-8')])
        # The author of the pull request may change the files that the ledger of the base lists for them.
        for author, warned in (('alice', ['lean/Proof/A000/A000001.lean']), ('Alice', ['lean/Proof/A000/A000001.lean']),
                               ('bob', ['lean/Proof/A000/A000001/P1.lean']),
                               ('carol', ['lean/Proof/A000/A000001.lean', 'lean/Proof/A000/A000001/P1.lean'])):
            report = check_proofs.Report()
            check_proofs.changed_files(check_proofs.Repo(self.root, head), self.base, head, report, author)
            self.assertEqual(sorted(f.path for f in report.findings.values() if f.rule == changed), warned)

    def test_changed_refutations(self):
        """The rules of a proof file: none is deleted, and one that is not of the author gives a warning."""
        for hash_ in ('P1', 'P2'):
            self.write(f'lean/Refuted/A000/A000001/{hash_}.lean', f'theorem A000001.{hash_}.incorrect : ¬ Spec := id\n')
        base = self.commit('refutations')
        new = 'theorem A000001.P3.incorrect : ¬ Spec := id\n'
        for path in ('A000/A000001/P3.lean', 'A000/A000001/P1.lean', 'A000/A000001.lean', 'A001/A000001/P3.lean'):
            self.write('lean/Refuted/' + path, new)
        os.remove(os.path.join(self.root, 'lean/Refuted/A000/A000001/P2.lean'))
        head = self.commit('head')
        self.git('checkout', '--quiet', base)
        report = check_proofs.Report()
        files = check_proofs.changed_files(check_proofs.Repo(self.root, head), base, head, report)
        self.assertEqual(files, [('lean/Refuted/A000/A000001/P1.lean', new), ('lean/Refuted/A000/A000001/P3.lean', new)])
        self.assertEqual(sorted((f.path, f.level, f.rule.split(',')[0]) for f in report.findings.values()), [
            ('lean/Refuted/A000/A000001.lean', 'error', 'Change only proof files and tactics'),
            ('lean/Refuted/A000/A000001/P1.lean', 'warning', 'Changes a proof file that is not one of the author of the '
                                                             'pull request in lean/contributors.tsv'),
            ('lean/Refuted/A000/A000001/P2.lean', 'error', 'Do not delete proof files'),
            ('lean/Refuted/A001/A000001/P3.lean', 'error', 'Change only proof files and tactics')])

    def test_theorem_in_another_file(self):
        repo, path = check_proofs.Repo(self.root, self.base), 'lean/Proof/A000/A000001/P1.lean'
        for checked, details in (('new.lean', [f'`A000001.P1.correct` in {path}']), (path, [])):
            report = check_proofs.Report(theorems=[check_proofs.Theorem(checked, 1, 'A000001.P1.correct', 'spec', '')])
            check_proofs.check_duplicates(repo, report, {checked})
            self.assertEqual([f.detail for f in report.findings.values() if f.level == 'error'], details)

    def tactics_pr(self, files, removed=()):
        """The findings (path, level, rule) of a pull request that writes files over a base with two tactics, a
        script and a function of Lean."""
        self.write('lean/Tactics/tactics.tsv', '# list\n0\tunfold\n1\tinduction\n')
        self.write('lean/Tactics/unfold.tactic', '-- Unfolds.\nintro n\nsimp only [{sequence}, {definitions}]\n')
        self.write('lean/Tactics/induction.lean', 'import Tactics.Shared.Induction\n')
        self.write('lean/Tactics/Shared/Induction.lean', 'import Tactics.Run\n')
        self.write('lean/contributors.tsv', 'Tactics/unfold.tactic\tbob\t2\t\t2026-12-14\t\n')
        base = self.commit('tactics')
        for path, text in files.items():
            self.write(path, text)
        for path in removed:
            os.remove(os.path.join(self.root, path))
        head = self.commit('head')
        self.git('checkout', '--quiet', base)
        report = check_proofs.Report()
        repo = check_proofs.Repo(self.root, head)
        check_proofs.check_files(repo, check_proofs.changed_files(repo, base, head, report, 'alice'), report)
        self.new_tactics = report.new_tactics
        return sorted((f.path, f.level, f.rule.split(':')[0]) for f in report.findings.values())

    def test_tactic_added(self):
        new = '-- Unfolds and rings.\nintro n\nsimp only [{sequence}, {definitions}, {references}]\n  ring\n'
        self.assertEqual(self.tactics_pr({'lean/Tactics/tactics.tsv': '# list\n0\tunfold\n1\tinduction\n2\tring_it\n',
                                          'lean/Tactics/ring_it.tactic': new}), [])
        self.assertEqual(self.new_tactics, ['ring_it'])
        # A new tactic has a script.
        self.assertEqual(self.tactics_pr({'lean/Tactics/tactics.tsv': '# list\n0\tunfold\n1\tinduction\n2\tempty\n',
                                          'lean/Tactics/empty.tactic': '-- Only says what it does.\n'}),
                         [('lean/Tactics/empty.tactic', 'error', 'A tactic has a script after its description')])
        # The functions of Lean and what they share are the project's own.
        other = 'Change only proof files and tactics, see CONTRIBUTING.md'
        self.assertEqual(self.tactics_pr({'lean/Tactics/induction.lean': 'import Tactics.Run\n',
                                          'lean/Tactics/Shared/Induction.lean': 'import Lean\n',
                                          'lean/Tactics/tactics.tsv': '# list\n0\tunfold\n1\tinduction\n2\tmine\n',
                                          'lean/Tactics/mine.lean': 'import Tactics.Run\n'}),
                         [('lean/Tactics/Shared/Induction.lean', 'error', other),
                          ('lean/Tactics/induction.lean', 'error', other),
                          ('lean/Tactics/mine.lean', 'error', other),
                          ('lean/Tactics/tactics.tsv', 'error', 'A tactic that the pull request appends is a file that it adds')])
        # Not listed, listed without a file, numbered wrong.
        self.assertEqual(self.tactics_pr({'lean/Tactics/ring_it.tactic': new}),
                         [('lean/Tactics/ring_it.tactic', 'error', 'Append the tactic to lean/Tactics/tactics.tsv')])

    def test_tactic_list_appends_only(self):
        rule = 'Append tactics to the list, do not change, reorder or remove one'
        self.assertEqual(self.tactics_pr({'lean/Tactics/tactics.tsv': '0\tinduction\n1\tunfold\n'}),
                         [('lean/Tactics/tactics.tsv', 'error', rule)])
        self.assertEqual(self.tactics_pr({'lean/Tactics/tactics.tsv': '# list\n0\tunfold\n1\tinduction\n3\tother\n'}),
                         [('lean/Tactics/tactics.tsv', 'error', 'A tactic that the pull request appends is a file that it adds'),
                          ('lean/Tactics/tactics.tsv', 'error', 'The tactics are numbered from 0 in their order')])

    def test_tactic_changed(self):
        # The script never changes, the description may, with a warning for a tactic of someone else. A changed
        # tactic is no new one.
        self.assertEqual(self.tactics_pr({'lean/Tactics/unfold.tactic': '-- Unfolds.\nintro n\nsimp\n'}),
                         [('lean/Tactics/unfold.tactic', 'error', 'Do not change the script of a tactic, add a new one')])
        self.assertEqual(self.tactics_pr({'lean/Tactics/unfold.tactic': '-- Unfolds it all.\nintro n\nsimp only [{sequence}, {definitions}]\n'}),
                         [('lean/Tactics/unfold.tactic', 'warning',
                           'Changes the description of a tactic that is not one of the author of the pull request in lean/contributors.tsv')])
        self.assertEqual(self.new_tactics, [])
        self.assertEqual(self.tactics_pr({}, removed=['lean/Tactics/unfold.tactic']),
                         [('lean/Tactics/unfold.tactic', 'error', 'Do not delete a tactic or the list of them')])

    def test_tactic_with_lemmas(self):
        rows = '# list\n0\tunfold\n1\tinduction\n2\tring_it\n'
        tactic = '-- By lemmas.\nimport Tactics.Lib.Windows\nintro n\nexact Tactics.Lib.Windows.t\n'
        lemmas = ('import Mathlib.Tactic\n\nnamespace Tactics.Lib.Windows\n\ntheorem t : True := trivial\n\n'
                  'end Tactics.Lib.Windows\n')
        new = {'lean/Tactics/tactics.tsv': rows, 'lean/Tactics/ring_it.tactic': tactic, 'lean/Tactics/Lib/Windows.lean': lemmas}
        self.assertEqual(self.tactics_pr(new), [])
        self.assertEqual(self.new_tactics, ['ring_it'])
        # Through another lemma file.
        self.assertEqual(self.tactics_pr({
            **new, 'lean/Tactics/Lib/Base.lean': lemmas.replace('Windows', 'Base'),
            'lean/Tactics/Lib/Windows.lean': 'import Tactics.Lib.Base\n' + lemmas}), [])
        # The file is missing, or nothing of the pull request uses it: then nothing would compile it.
        self.assertEqual(self.tactics_pr({**new, 'lean/Tactics/ring_it.tactic': tactic.replace('Windows', 'Window')}),
                         [('lean/Tactics/Lib/Windows.lean', 'error', 'Add a lemma file with the tactic that imports it'),
                          ('lean/Tactics/ring_it.tactic', 'error', 'The imported module does not exist')])
        self.assertEqual(self.tactics_pr({'lean/Tactics/Lib/Windows.lean': lemmas}),
                         [('lean/Tactics/Lib/Windows.lean', 'error', 'Add a lemma file with the tactic that imports it')])
        # Only files of its name go in Lib.
        self.assertEqual([rule for _, _, rule in self.tactics_pr({'lean/Tactics/Lib/windows.lean': lemmas})],
                         ['Change only proof files and tactics, see CONTRIBUTING.md'])

    def test_lemmas_changed(self):
        """As the script of a tactic: the keys of the proofs that a tactic found cover its lemma files."""
        self.write('lean/Tactics/Lib/Windows.lean', 'import Mathlib.Tactic\n')
        self.write('lean/Tactics/by_lemmas.tactic', '-- By lemmas.\nimport Tactics.Lib.Windows\nintro n\n')
        self.assertEqual(self.tactics_pr({'lean/Tactics/Lib/Windows.lean': 'import Mathlib.Tactic\n\n-- More.\n'}),
                         [('lean/Tactics/Lib/Windows.lean', 'error', 'Do not change a lemma file, add a new one')])
        self.assertEqual(self.tactics_pr({}, removed=['lean/Tactics/Lib/Windows.lean']),
                         [('lean/Tactics/Lib/Windows.lean', 'error', 'Do not delete a lemma file')])
        self.assertEqual(self.tactics_pr({'lean/Tactics/by_lemmas.tactic': '-- By lemmas.\nintro n\n'}),
                         [('lean/Tactics/by_lemmas.tactic', 'error', 'Do not change the script of a tactic, add a new one')])

    def test_tactic_script(self):
        def findings(text):
            report = check_proofs.Report()
            check_proofs.check_tactic(Repo(), 'lean/Tactics/t.tactic', text, report)
            return sorted((f.line, f.rule.split(':')[0].split(' (')[0]) for f in report.findings.values())
        self.assertEqual(findings('-- Fine.\nintro n\nsimp only [{sequence}] -- a comment\nomega\n'), [])
        self.assertEqual(findings('intro n\n'), [(1, 'A tactic file starts with comment lines')])
        self.assertEqual(findings('-- Lemmas.\nimport Tactics.Lib.Windows\nexact Tactics.Lib.Windows.t\n'), [])
        self.assertEqual(findings('-- Lemmas.\nimport Tactics.Lib.Other\n\nintro n\n'),
                         [(2, 'The imported module does not exist'),
                          (3, 'The script starts at the start of its line, the release indents it')])
        command = 'A command that is not allowed, see "Allowed commands" in CONTRIBUTING.md'
        self.assertEqual(findings('-- Another module.\nimport Mathlib.Tactic\nintro n\n'), [(2, command)])
        self.assertEqual(findings('-- Late.\nintro n\nimport Tactics.Lib.Windows\n'), [(3, command)])
        self.assertEqual(findings('-- Of the export, no script.\n'), [])
        self.assertEqual(findings('-- Indented.\n  intro n\n'), [(2, 'The script starts at the start of its line, the release indents it')])
        self.assertEqual(findings('-- Slot.\nsimp [{sequense}]\n'), [(2, 'Unknown slot')])
        self.assertEqual(findings('-- Budget.\nset_option maxHeartbeats 400000 in\n  simp\n'),
                         [(2, 'A tactic runs with the heartbeats of the release')])
        self.assertEqual(findings('-- Code.\nintro n\nrun_tac pure ()\n'),
                         [(3, 'Nothing that runs code, reads files or uses the network while Lean compiles the file')])
        self.assertEqual(findings('-- A command.\nsimp\ntheorem t : True := trivial\n'), [(3, 'A command that is not allowed, see "Allowed commands" in CONTRIBUTING.md')])
        self.assertEqual(findings('-- Sorry.\nsorry\n'), [(2, 'No `sorry` or `admit`')])
        self.assertEqual(findings('-- String.\ntrace "x"\n'), [(2, 'No strings in a tactic'),
                                                                (2, 'Nothing that runs code, reads files or uses the network while Lean compiles the file')])

    def test_named_files(self):
        tactic = '-- Unfolds.\nintro n\nsimp\n'
        self.write('draft/ring_it.tactic', tactic)
        self.write('lean/Tactics/ring_it.tactic', tactic)
        repo = check_proofs.Repo(self.root, 'HEAD')

        def named(path):
            report = check_proofs.Report()
            files = check_proofs.named_files(repo, [os.path.join(self.root, path)], report)
            check_proofs.check_files(repo, files, report)
            return files, [f.rule.split(' (')[0] for f in report.findings.values()]
        # Outside the layout only its path is wrong, it is not checked as a proof file.
        self.assertEqual(named('draft/ring_it.tactic'), ([], ['Not a proof file or a tactic']))
        self.assertEqual(named('lean/Tactics/ring_it.tactic'), ([('lean/Tactics/ring_it.tactic', tactic)], []))
        self.write(LEMMA_PATH, 'import Mathlib.Tactic\n')
        self.assertEqual(named(LEMMA_PATH), ([(LEMMA_PATH, 'import Mathlib.Tactic\n')], []))
        # A listed tactic has its script, or the function of Lean that writes it.
        listed = '0\tring_it\n1\tfunction\n2\tnothing\n'
        self.write('lean/Tactics/tactics.tsv', listed)
        self.write('lean/Tactics/function.lean', 'import Tactics.Run\n')
        report = check_proofs.Report()
        check_proofs.named_files(repo, [os.path.join(self.root, 'lean/Tactics/tactics.tsv')], report)
        self.assertEqual([(f.line, f.rule, f.detail) for f in report.findings.values()],
                         [(3, 'A listed tactic has a file',
                           'lean/Tactics/nothing.tactic, or lean/Tactics/nothing.lean for a function of Lean')])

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
