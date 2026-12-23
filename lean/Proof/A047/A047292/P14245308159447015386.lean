import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `a(n-3)+7` with `a(0)=2, a(1)=4, a(2)=6` -/
theorem A047292.P14245308159447015386.correct : A047292.P14245308159447015386.Spec := by
  intro n
  have hA : ∀ t : ℕ, A047292 (t + 1) = ⌊((7 * (t + 1) : ℤ) - 1 : ℚ) / 3⌋ := by
    intro t
    simp [A047292, A047292.P3975331011880897353.a]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hlt : n < 3
    · interval_cases n <;> norm_num [P14245308159447015386.a, SequenceMachineLib.rec_of_lt, A047292, A047292.P3975331011880897353.a]
    · have hge : 3 ≤ n := by omega
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
      have hrec : P14245308159447015386.a (k + 3) = P14245308159447015386.a k + 7 := by
        have hlen : ([2, 4, 6] : List ℕ).length ≤ k + 3 := by
          have h3 : ([2, 4, 6] : List ℕ).length = 3 := rfl
          omega
        have hsub : k + 3 - 3 = k := by omega
        have hlt2 : k < k + 3 := by omega
        unfold P14245308159447015386.a
        rw [SequenceMachineLib.rec_of_le _ _ hlen]
        simp [hsub, hlt2]
      have ihk := ih k (by omega)
      have hA3 : A047292 (k + 3 + 1) = ⌊((7 * ((k + 3) + 1) : ℤ) - 1 : ℚ) / 3⌋ := by
        simp [A047292, A047292.P3975331011880897353.a]
      have hrat : ((7 * ((k + 3) + 1) : ℤ) - 1 : ℚ) / 3 = ((7 * (k + 1) : ℤ) - 1 : ℚ) / 3 + ((7 : ℤ) : ℚ) := by push_cast; ring
      have hfloor : ∀ r : ℚ, ⌊r + ((7 : ℤ) : ℚ)⌋ = ⌊r⌋ + 7 := by
        intro r
        rw [Int.floor_eq_iff]
        push_cast
        have h1 : (⌊r⌋ : ℚ) ≤ r := Int.floor_le r
        have h2 : r < (⌊r⌋ : ℚ) + 1 := Int.lt_floor_add_one r
        constructor <;> linarith
      rw [hrec, Nat.cast_add, ihk, hA k, hA3, hrat, hfloor]
      simp
