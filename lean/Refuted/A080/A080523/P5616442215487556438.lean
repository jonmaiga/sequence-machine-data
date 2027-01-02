-- n = 60
import Prog.A080.A0805
import Mathlib.Tactic

open SequenceMachineLib

/-- A080523(n) = n^n - n*(n-1)/2. The program sums the differences of `n^n % 61^n`, and 61^61 % 61^61 = 0: at 60 it
gives -1830, the sequence is 61^61 - 1830. -/
theorem A080523.P5616442215487556438.incorrect : ¬ A080523.P5616442215487556438.Spec := by
  intro h
  have := h 60
  have e : (∑ j ∈ Finset.range (60 + 1), ((((j + 1) ^ (j + 1) % 61 ^ (j + 1) : ℕ) : ℤ) - ((j ^ j % 61 ^ j : ℕ) : ℤ) - (j : ℤ)))
      = -1830 := by decide +kernel
  simp only [A080523, A080523.P5616442215487556438.a, A080523.P5616442215487556438.f1,
    A080523.P5616442215487556438.f2, A080523.P14095879298271878108.a, memo, e] at this
  norm_num [Nat.choose_two_right] at this
