import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `floor(or(1, 6*n)/5)` -/
theorem A047256.P14635316596202509192.correct : A047256.P14635316596202509192.Spec := by
  intro n
  have hlor : Nat.lor 1 (6 * n) = 6 * n + 1 := by
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      simp [Nat.testBit_lor]
      omega
    | succ i =>
      have e1 : (6 * n) / 2 = 3 * n := by omega
      have e2 : (6 * n + 1) / 2 = 3 * n := by omega
      have h1 : Nat.testBit 1 (i + 1) = false := by
        rw [← Nat.testBit_div_two]
        simp
      have ha : Nat.testBit (6 * n) (i + 1) = Nat.testBit (3 * n) i := by
        rw [← Nat.testBit_div_two, e1]
      have hb : Nat.testBit (6 * n + 1) (i + 1) = Nat.testBit (3 * n) i := by
        rw [← Nat.testBit_div_two, e2]
      simp [Nat.testBit_lor, h1, ha, hb]
  have hf1 := Int.floor_le (((n : ℚ) + 1) / 5)
  have hf2 := Int.lt_floor_add_one (((n : ℚ) + 1) / 5)
  simp only [P14635316596202509192.a, A047256, A047256.P10615447941484584023.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  rw [hlor, Int.floor_eq_iff]
  constructor <;> push_cast <;> push_cast at hf1 hf2 <;> linarith
