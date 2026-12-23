import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[C(2, and(1, n))]+2*n` -/
theorem A047383.P4241076387748063210.correct : A047383.P4241076387748063210.Spec := by
  intro n
  have htest : ∀ i : ℕ, Nat.testBit 1 i = decide (i < 1) := by
    intro i
    by_cases hi : i < 1
    · interval_cases i <;> decide
    · have e : (1 : ℕ) % 2 ^ 1 = 1 := by norm_num
      rw [← e, Nat.testBit_mod_two_pow]
      simp [hi]
  have hland : ∀ m : ℕ, Nat.land 1 m = m % 2 := by
    intro m
    apply Nat.eq_of_testBit_eq
    intro i
    show ((1 &&& m).testBit i) = (m % 2).testBit i
    rw [Nat.testBit_land, htest i]
    have e : (2 : ℕ) = 2 ^ 1 := by norm_num
    rw [e, Nat.testBit_mod_two_pow]
  have hf : ∀ j : ℕ, A047383.P4241076387748063210.f1 j = 1 + j % 2 := by
    intro j
    simp only [A047383.P4241076387748063210.f1, SequenceMachineLib.memo_apply]
    rw [hland j]
    by_cases hj : j % 2 = 0
    · rw [hj]
      decide
    · have hj1 : j % 2 = 1 := by omega
      rw [hj1]
      decide
  have ha_add : ∀ m : ℕ, A047383.P4241076387748063210.a (m + 2) = A047383.P4241076387748063210.a m + 7 := by
    intro m
    simp only [A047383.P4241076387748063210.a, SequenceMachineLib.memo_apply]
    rw [show m + 2 + 1 = (m + 1) + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ, hf (m + 1), hf ((m + 1) + 1)]
    omega
  have hA_add : ∀ m : ℕ, A047383 (m + 2 + 1) = A047383 (m + 1) + 7 := by
    intro m
    simp only [A047383, A047383.P13166064916328592741.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
    have e : ((7 * (↑(m + 2) : ℚ) + 2) / 2) = ((7 * (↑m : ℚ) + 2) / 2) + ((7 : ℤ) : ℚ) := by
      push_cast
      ring
    rw [e]
    simp
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    cases n with
    | zero =>
      have ha0 : A047383.P4241076387748063210.a 0 = 1 := by
        simp only [A047383.P4241076387748063210.a, SequenceMachineLib.memo_apply, Finset.sum_range_succ, Finset.sum_range_zero]
        rw [hf 0]
      have hA0 : A047383 (0 + 1) = (1 : ℤ) := by
        simp only [A047383, A047383.P13166064916328592741.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
        norm_num
      rw [ha0]
      exact hA0.symm
    | succ n =>
      cases n with
      | zero =>
        have ha1 : A047383.P4241076387748063210.a 1 = 5 := by
          simp only [A047383.P4241076387748063210.a, SequenceMachineLib.memo_apply, Finset.sum_range_succ, Finset.sum_range_zero]
          rw [hf 0, hf 1]
        have hA1 : A047383 (1 + 1) = (5 : ℤ) := by
          simp only [A047383, A047383.P13166064916328592741.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
          norm_num
        rw [ha1]
        exact hA1.symm
      | succ m =>
        have IHm := IH m (by omega)
        have hcast : (A047383.P4241076387748063210.a (m + 2) : ℤ) = (A047383.P4241076387748063210.a m : ℤ) + 7 := by
          simp [ha_add m]
        have step : (A047383.P4241076387748063210.a (m + 2) : ℤ) = A047383 (m + 2 + 1) := by
          rw [hcast, IHm, hA_add m]
        exact step
