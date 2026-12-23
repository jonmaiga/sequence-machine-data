import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[(n-1)%3+1]` -/
theorem A047242.P10288392184035907842.correct : A047242.P10288392184035907842.Spec := by
  unfold P10288392184035907842.Spec
  intro n
  have hfloor : ∀ k : ℕ, ⌊(k : ℚ) / 3⌋ = (((k / 3 : ℕ) : ℤ)) := by
    intro k
    have h1 : 3 * (k / 3) ≤ k := by omega
    have h2 : k < 3 * (k / 3 + 1) := by omega
    have hq1 : (3 : ℚ) * (((k / 3 : ℕ) : ℚ)) ≤ (k : ℚ) := by exact_mod_cast h1
    have hq2 : (k : ℚ) < (3 : ℚ) * ((((k / 3 : ℕ) : ℚ)) + 1) := by exact_mod_cast h2
    rw [Int.floor_eq_iff]
    simp only [Int.cast_natCast]
    constructor <;> linarith
  have ha_eq : ∀ m : ℕ, P10288392184035907842.a m = ∑ j ∈ Finset.range (m + 1), P10288392184035907842.f1 j := by
    intro m
    simp only [P10288392184035907842.a, SequenceMachineLib.memo_apply]
  have ha_succ : ∀ m : ℕ, P10288392184035907842.a (m + 1) = P10288392184035907842.a m + P10288392184035907842.f1 (m + 1) := by
    intro m
    rw [ha_eq (m + 1), Finset.sum_range_succ, ← ha_eq m]
  have hf0 : P10288392184035907842.f1 0 = 0 := rfl
  have hf : ∀ k : ℕ, P10288392184035907842.f1 (k + 1) = (((k % 3 : ℕ) : ℤ)) + 1 := by
    intro k
    have hcast : (((k + 1 : ℕ) : ℤ) - 1) = (k : ℤ) := by
      push_cast
      ring
    simp only [P10288392184035907842.f1, SequenceMachineLib.memo_apply, hcast]
    have h1 : Int.tmod (k : ℤ) 3 = (((k % 3 : ℕ) : ℤ)) := rfl
    rw [h1]
  have hmain : ∀ m : ℕ, P10288392184035907842.a m = (m : ℤ) + (((m / 3 : ℕ) : ℤ)) + ((((2 * m) / 3 : ℕ) : ℤ)) := by
    intro m
    induction m with
    | zero =>
      rw [ha_eq 0]
      simp [hf0]
    | succ k ih =>
      rw [ha_succ k, ih, hf k]
      have h2 : 2 * (k + 1) = 2 * k + 2 := by ring
      rw [h2]
      rcases (by omega : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2) with h | h | h <;> omega
  have hR : A047242 (n + 1) = (n : ℤ) + (((n / 3 : ℕ) : ℤ)) + ((((2 * n) / 3 : ℕ) : ℤ)) := by
    have hsub : n + 1 - 1 = n := by omega
    have harg : (((2 * (n + 1) : ℤ) - 2 : ℚ)) = (((2 * n : ℕ) : ℚ)) := by
      push_cast
      ring
    have hfloor2 : ⌊(((2 * (n + 1) : ℤ) - 2 : ℚ)) / 3⌋ = ((((2 * n) / 3 : ℕ) : ℤ)) := by
      rw [harg, hfloor (2 * n)]
    simp only [A047242, hsub, A047242.P3888921886104642664.a, SequenceMachineLib.memo_apply, hfloor n, hfloor2]
  rw [hmain n, hR]
