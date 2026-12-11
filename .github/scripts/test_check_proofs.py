#!/usr/bin/env python3
"""Tests of check_proofs.py: python3 .github/scripts/test_check_proofs.py

Each case is a proof file and the rules it must break, none for a file that must pass. Many cases are ways to hide a
command from the script that Lean would run, keep them when a rule changes.
"""

import os
import sys
import unittest

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import check_proofs  # noqa: E402

PATH = 'lean/Proof/A000/A000045.lean'
HEADER = 'import Prog.A000.A0000\nimport Mathlib.Tactic\n\n'


class Repo:
    """A repository with the sequence A000045 (programs P1, canonical, and P2) and the undefined A000001."""

    def definition(self, seq):
        return {'A000045': 'def', 'A000001': 'opaque'}.get(seq)

    def exists(self, path):
        return path == 'lean/Prog/A000/A0000.lean'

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


def rules(text, header=HEADER):
    report = check_proofs.Report()
    check_proofs.check_file(Repo(), PATH, header + text, report)
    check_proofs.check_duplicates(Repo(), report, {PATH})
    return [f.rule for f in report.findings.values() if f.level == 'error'], report


PASS = {
    'anchor and Spec proof': '''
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
}


class CheckProofs(unittest.TestCase):
    def test_pass(self):
        for name, text in PASS.items():
            with self.subTest(name):
                self.assertEqual(rules(text.replace('\n        ', '\n'))[0], [])

    def test_fail(self):
        for name, (text, expected) in FAIL.items():
            with self.subTest(name):
                header = 'import Lean.Elab\n\n' if name == 'other import' else HEADER
                found = rules(text, header)[0]
                for part in expected:
                    self.assertTrue(any(part in rule for rule in found), f'no rule with {part!r} in {found}')

    def test_theorems(self):
        report = rules(PASS['anchor and Spec proof'].replace('\n        ', '\n'))[1]
        self.assertEqual([(t.name, t.kind, t.program) for t in report.theorems],
                         [('A000045.anchor', 'anchor', ''), ('A000045.P2.correct', 'spec', 'F(n-1)+F(n-2)')])
        self.assertEqual(report.theorems[0].statement, '(n : ℕ) : A000045 n = (Nat.fib n : ℤ)')

    def test_names_as_lean_reads_them(self):
        names = [m.group(1) for m in check_proofs.LEXEME.finditer("x.sorry .sorry 0open 1e5end h.1.le ℝ≥0by_elab")
                 if m.group(1)]
        self.assertEqual(names, ['x.sorry', 'sorry', 'open', 'end', 'h', 'le', 'ℝ', 'by_elab'])


if __name__ == '__main__':
    unittest.main()
