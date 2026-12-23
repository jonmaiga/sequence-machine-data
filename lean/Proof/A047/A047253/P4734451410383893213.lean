import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `ceil(or(1, 6*n)/5)` -/
theorem A047253.P4734451410383893213.correct : A047253.P4734451410383893213.Spec := by
  intro n
  have hlor : Nat.lor 1 (6 * n) = 6 * n + 1 := by
    apply Nat.eq_of_testBit_eq
    intro i
    change ((1 : ℕ) ||| (6 * n)).testBit i = (6 * n + 1).testBit i
    rw [Nat.testBit_lor]
    cases i with
    | zero =>
        have e1 : 6 * n = 2 * (3 * n) := by ring
        have e2 : 6 * n + 1 = 2 * (3 * n) + 1 := by ring
        rw [e2, e1]
        simp [Nat.testBit_zero]
    | succ i =>
        have h1 : (6 * n) / 2 = 3 * n := by omega
        have h2 : (6 * n + 1) / 2 = 3 * n := by omega
        simp only [Nat.testBit_succ, h1, h2]
        simp
  have hn1 : n + 1 - 1 = n := by omega
  have hf_le : (⌊((n : ℚ) + 5) / 5⌋ : ℚ) ≤ ((n : ℚ) + 5) / 5 := Int.floor_le _
  have hf_gt_int : (n : ℤ) < 5 * ⌊((n : ℚ) + 5) / 5⌋ := by
    have h : (n : ℚ) < 5 * (⌊((n : ℚ) + 5) / 5⌋ : ℚ) := by
      have hlt := Int.lt_floor_add_one (((n : ℚ) + 5) / 5)
      linarith
    exact_mod_cast h
  have hf_q : (n : ℚ) + 1 ≤ 5 * (⌊((n : ℚ) + 5) / 5⌋ : ℚ) := by
    have h2 : (n : ℤ) + 1 ≤ 5 * ⌊((n : ℚ) + 5) / 5⌋ := by omega
    exact_mod_cast h2
  simp only [P4734451410383893213.a, A047253, P308557480160559524.a,
    SequenceMachineLib.memo_apply, hn1, hlor]
  push_cast
  rw [Int.ceil_eq_iff]
  refine ⟨?_, ?_⟩ <;> push_cast <;> linarith
