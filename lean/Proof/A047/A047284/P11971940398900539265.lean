import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `2*ceil((2*n+1)/3)+n` -/
theorem A047284.P11971940398900539265.correct : A047284.P11971940398900539265.Spec := by
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih
  have ha : ∀ m, P11971940398900539265.a m = 2 * ⌈(2 * (m : ℚ) + 1) / 3⌉ + (m : ℤ) := fun m => rfl
  have ha3 : ∀ m, P11971940398900539265.a (m + 3) = P11971940398900539265.a m + 7 := by
    intro m
    rw [ha (m + 3), ha m]
    have hceil : ⌈(2 * ((m + 3 : ℕ) : ℚ) + 1) / 3⌉ = ⌈(2 * (m : ℚ) + 1) / 3⌉ + 2 := by
      have heq : (2 * ((m + 3 : ℕ) : ℚ) + 1) / 3 = (2 * (m : ℚ) + 1) / 3 + ((2 : ℤ) : ℚ) := by
        push_cast
        ring
      rw [heq]
      apply le_antisymm
      · apply Int.ceil_le.mpr
        have h := Int.le_ceil ((2 * (m : ℚ) + 1) / 3)
        push_cast
        linarith
      · have h : ⌈(2 * (m : ℚ) + 1) / 3⌉ ≤ ⌈(2 * (m : ℚ) + 1) / 3 + ((2 : ℤ) : ℚ)⌉ - 2 := by
          apply Int.ceil_le.mpr
          have h2 := Int.le_ceil ((2 * (m : ℚ) + 1) / 3 + ((2 : ℤ) : ℚ))
          push_cast at h2 ⊢
          linarith
        omega
    rw [hceil]
    push_cast
    ring
  have hR : ∀ m, A047284 (m + 1) = SequenceMachineLib.rec [2, 3, 6, 9] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) m := fun m => rfl
  by_cases hn : n < 4
  · interval_cases n <;> norm_num [hR, ha, SequenceMachineLib.rec_of_lt]
  · have hn4 : 4 ≤ n := by omega
    rw [hR n, SequenceMachineLib.rec_of_le ([2, 3, 6, 9] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (by simpa using hn4)]
    dsimp only
    rw [if_pos (by omega : n - 1 < n), if_pos (by omega : n - 3 < n), if_pos (by omega : n - 4 < n)]
    have ih1 : P11971940398900539265.a (n - 1) = SequenceMachineLib.rec [2, 3, 6, 9] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n - 1) := (ih (n - 1) (by omega)).trans (hR (n - 1))
    have ih3 : P11971940398900539265.a (n - 3) = SequenceMachineLib.rec [2, 3, 6, 9] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n - 3) := (ih (n - 3) (by omega)).trans (hR (n - 3))
    have ih4 : P11971940398900539265.a (n - 4) = SequenceMachineLib.rec [2, 3, 6, 9] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n - 4) := (ih (n - 4) (by omega)).trans (hR (n - 4))
    rw [← ih1, ← ih3, ← ih4]
    have e1 : P11971940398900539265.a n = P11971940398900539265.a (n - 3) + 7 := by
      have htmp := ha3 (n - 3)
      rwa [show n - 3 + 3 = n by omega] at htmp
    have e2 : P11971940398900539265.a (n - 1) = P11971940398900539265.a (n - 4) + 7 := by
      have htmp := ha3 (n - 4)
      rwa [show n - 4 + 3 = n - 1 by omega] at htmp
    rw [e1, e2]
    ring
