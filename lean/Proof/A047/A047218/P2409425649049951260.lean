import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `round(∑{#}[2, n/#!])` -/
theorem A047218.P2409425649049951260.correct : A047218.P2409425649049951260.Spec := by
  intro n
  have hf1 : P2409425649049951260.f1 n = 2 := by
    simp [P2409425649049951260.f1]
  have hsum : (∑ k ∈ Finset.range (P2409425649049951260.f1 n + 1), (n : ℚ) / (Nat.factorial k : ℚ)) = 5 * (n : ℚ) / 2 := by
    rw [hf1]
    simp [Finset.sum_range_succ] <;> ring
  have hL : P2409425649049951260.a n = ⌊5 * (n : ℚ) / 2 + 1 / 2⌋ := by
    simp only [P2409425649049951260.a, SequenceMachineLib.memo_apply, hsum]
    have hnonneg : (0 : ℚ) ≤ 5 * (n : ℚ) / 2 := by positivity
    unfold SequenceMachineLib.roundAway
    rw [if_pos hnonneg]
  rw [hL]
  simp only [A047218, A047218.P12362791311827323868.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  have hb1 := Int.floor_le (5 * ((n : ℚ) + 1) / 2)
  have hb2 := Int.lt_floor_add_one (5 * ((n : ℚ) + 1) / 2)
  rw [Int.floor_eq_iff]
  constructor <;> push_cast <;> linarith
