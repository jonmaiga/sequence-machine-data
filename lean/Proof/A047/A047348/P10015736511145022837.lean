import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `7*floor(n/2)+3+(-1)^(n+1)` -/
theorem A047348.P10015736511145022837.correct : A047348.P10015736511145022837.Spec := by
  have hb0 : P8293776699486499960.a 0 = 2 := by
    unfold P8293776699486499960.a
    have hlt : (0 : ℕ) < ([2] : List ℤ).length := Nat.zero_lt_one
    rw [SequenceMachineLib.rec_of_lt _ _ hlt]
    simp
  have hb : ∀ m : ℕ, P8293776699486499960.a (m + 1) =
      7 * ((m : ℤ) + 2) - P8293776699486499960.a m - 8 := by
    intro m
    have hle : ([2] : List ℤ).length ≤ m + 1 := Nat.le_add_left 1 m
    have h := SequenceMachineLib.rec_of_le ([2] : List ℤ)
      (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 8) hle
    unfold P8293776699486499960.a
    rw [h]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    rw [if_pos (show m < m + 1 by omega)]
    ring
  have hf0 : P10015736511145022837.a 0 = 2 := by
    unfold P10015736511145022837.a
    simp
  have hf1 : P10015736511145022837.a (0 + 1) = 4 := by
    have hfloor1 : ⌊(((0 + 1 : ℕ) : ℚ) / 2)⌋ = 0 := by
      rw [Int.floor_eq_iff]
      constructor <;> norm_num
    unfold P10015736511145022837.a
    simp only [SequenceMachineLib.memo_apply]
    rw [hfloor1]
    norm_num
  have hb1 : P8293776699486499960.a (0 + 1) = 4 := by
    rw [hb 0, hb0]
    norm_num
  have hf2 : ∀ m : ℕ, P10015736511145022837.a ((m + 1) + 1) =
      P10015736511145022837.a m + 7 := by
    intro m
    have hfloor : ⌊((((m + 1) + 1 : ℕ) : ℚ) / 2)⌋ = ⌊(m : ℚ) / 2⌋ + 1 := by
      have e : ((((m + 1) + 1 : ℕ) : ℚ) / 2) = (m : ℚ) / 2 + 1 := by
        push_cast
        ring
      rw [e, Int.floor_add_one]
    have hpow : (-1 : ℤ) ^ (((m + 1) + 1) + 1) = (-1) ^ (m + 1) := by
      have e : ((m + 1) + 1) + 1 = (m + 1) + 2 := by ring
      rw [e, pow_add]
      norm_num
    unfold P10015736511145022837.a
    simp only [SequenceMachineLib.memo_apply]
    rw [hfloor, hpow]
    ring
  have key : ∀ n : ℕ, P10015736511145022837.a n = P8293776699486499960.a n ∧
      P10015736511145022837.a (n + 1) = P8293776699486499960.a (n + 1) := by
    intro n
    induction n with
    | zero =>
      exact ⟨by rw [hf0, hb0], by rw [hf1, hb1]⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      rw [hf2 n, ih.1, hb (n + 1), hb n]
      push_cast
      ring
  intro n
  have hn := (key n).1
  rw [hn]
  simp [A047348]
