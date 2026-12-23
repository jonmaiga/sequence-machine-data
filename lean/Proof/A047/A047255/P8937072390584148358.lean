import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `2*(n+1)-1-floor((n+1)/2)+floor((n+1)/4)-floor((n+2)/4)` -/
theorem A047255.P8937072390584148358.correct : A047255.P8937072390584148358.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < 4
    · have hb0 : P1071511240433996966.a 0 = 1 := by
        have h := SequenceMachineLib.rec_of_lt [1, 2, 3, 5]
          (fun n a => a (n - 4) + 6) (show 0 < [1, 2, 3, 5].length by decide)
        simpa [P1071511240433996966.a] using h
      have hb1 : P1071511240433996966.a 1 = 2 := by
        have h := SequenceMachineLib.rec_of_lt [1, 2, 3, 5]
          (fun n a => a (n - 4) + 6) (show 1 < [1, 2, 3, 5].length by decide)
        simpa [P1071511240433996966.a] using h
      have hb2 : P1071511240433996966.a 2 = 3 := by
        have h := SequenceMachineLib.rec_of_lt [1, 2, 3, 5]
          (fun n a => a (n - 4) + 6) (show 2 < [1, 2, 3, 5].length by decide)
        simpa [P1071511240433996966.a] using h
      have hb3 : P1071511240433996966.a 3 = 5 := by
        have h := SequenceMachineLib.rec_of_lt [1, 2, 3, 5]
          (fun n a => a (n - 4) + 6) (show 3 < [1, 2, 3, 5].length by decide)
        simpa [P1071511240433996966.a] using h
      interval_cases n <;> norm_num [P8937072390584148358.a, A047255, hb0, hb1, hb2, hb3]
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
      have ihk := ih k (by omega)
      have hb_eq : P1071511240433996966.a (k + 4) = P1071511240433996966.a k + 6 := by
        have hlen : [1, 2, 3, 5].length ≤ k + 4 := by
          have h4 : [1, 2, 3, 5].length = 4 := rfl
          omega
        have h := SequenceMachineLib.rec_of_le [1, 2, 3, 5]
          (fun n a => a (n - 4) + 6) hlen
        have hlt : k + 4 - 4 < k + 4 := by omega
        simpa [P1071511240433996966.a, hlt] using h
      have hf1 : ⌊(((k + 4 : ℕ) : ℚ) + 1) / 2⌋ = ⌊((k : ℚ) + 1) / 2⌋ + 2 := by
        have he : (((k + 4 : ℕ) : ℚ) + 1) / 2 = ((k : ℚ) + 1) / 2 + ((2 : ℤ) : ℚ) := by
          push_cast
          ring
        rw [he, Int.floor_add_intCast]
      have hf2 : ⌊(((k + 4 : ℕ) : ℚ) + 1) / 4⌋ = ⌊((k : ℚ) + 1) / 4⌋ + 1 := by
        have he : (((k + 4 : ℕ) : ℚ) + 1) / 4 = ((k : ℚ) + 1) / 4 + ((1 : ℤ) : ℚ) := by
          push_cast
          ring
        rw [he, Int.floor_add_intCast]
      have hf3 : ⌊(((k + 4 : ℕ) : ℚ) + 2) / 4⌋ = ⌊((k : ℚ) + 2) / 4⌋ + 1 := by
        have he : (((k + 4 : ℕ) : ℚ) + 2) / 4 = ((k : ℚ) + 2) / 4 + ((1 : ℤ) : ℚ) := by
          push_cast
          ring
        rw [he, Int.floor_add_intCast]
      simp only [P8937072390584148358.a, SequenceMachineLib.memo_apply, A047255] at ihk ⊢
      simp only [Nat.add_sub_cancel] at ihk ⊢
      rw [hf1, hf2, hf3, hb_eq]
      push_cast at ihk ⊢
      linear_combination ihk
