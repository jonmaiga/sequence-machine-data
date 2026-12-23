import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `ceil(7*gcd(n, n)/3)` -/
theorem A047390.P4837571767284080826.correct : A047390.P4837571767284080826.Spec := by
  intro n
  have hgcd : Nat.gcd n n = n := Nat.gcd_eq_left dvd_rfl
  have h1 := Int.le_ceil ((n : ℚ) / 3)
  have h2 := Int.ceil_lt_add_one ((n : ℚ) / 3)
  simp only [P4837571767284080826.a, A047390, A047390.P16633236360033250436.a, SequenceMachineLib.memo_apply, hgcd, Nat.add_sub_cancel]
  rw [Int.ceil_eq_iff]
  constructor <;> push_cast <;> linarith
