import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `round(3*xor(1, 2*n)/5)` -/
theorem A047253.P10780143013576502628.correct : A047253.P10780143013576502628.Spec := by
  intro n
  have hxor : Nat.xor 1 (2 * n) = 2 * n + 1 := by
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      simp [Nat.testBit_xor] <;> omega
    | succ i =>
      have ht1 : Nat.testBit 1 (i + 1) = false := by
        simp [Nat.testBit_succ]
      have htm : Nat.testBit (2 * n) (i + 1) = Nat.testBit n i := by
        rw [Nat.testBit_succ, show (2 * n) / 2 = n by omega]
      have ht2 : Nat.testBit (2 * n + 1) (i + 1) = Nat.testBit n i := by
        rw [Nat.testBit_succ, show (2 * n + 1) / 2 = n by omega]
      simp [Nat.testBit_xor, ht1, htm, ht2]
  simp only [P10780143013576502628.a, A047253,
    A047253.P308557480160559524.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  rw [hxor]
  have hx_nonneg : (0 : ℚ) ≤ 3 * (((2 * n + 1 : ℕ) : ℚ) / 5) := by positivity
  unfold SequenceMachineLib.roundAway
  rw [if_pos hx_nonneg]
  set m : ℤ := ⌊((n : ℚ) + 5) / 5⌋ with hm
  have hle : (m : ℚ) ≤ ((n : ℚ) + 5) / 5 := by
    rw [hm]
    exact Int.floor_le _
  have hlt : ((n : ℚ) + 5) / 5 < (m : ℚ) + 1 := by
    rw [hm]
    exact Int.lt_floor_add_one _
  have hle5 : 5 * (m : ℚ) ≤ (n : ℚ) + 5 := by linarith
  have hlt5 : (n : ℚ) < 5 * (m : ℚ) := by linarith
  have hlt_int : (n : ℤ) < 5 * m := by exact_mod_cast hlt5
  have hupper_int : 2 * (n : ℤ) + 1 < 10 * m := by omega
  have hupper : (2 : ℚ) * (n : ℚ) + 1 < 10 * (m : ℚ) := by exact_mod_cast hupper_int
  apply Int.floor_eq_iff.mpr
  constructor
  · push_cast
    linarith
  · push_cast
    linarith
