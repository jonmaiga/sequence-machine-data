import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `floor((5*(n+1)-2)/2)` -/
theorem A047209.P1489556886948809795.correct : A047209.P1489556886948809795.Spec := by
  intro n
  have key : ∀ k : ℕ, (A047209.P980479515713272986.a k : ℤ) =
      ⌊((5 * (k + 1) : ℤ) - 2 : ℚ) / 2⌋ := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 2
      · interval_cases k
        · have h0 : A047209.P980479515713272986.a 0 = 1 := by
            simp [A047209.P980479515713272986.a, SequenceMachineLib.rec_of_lt]
          rw [h0]
          norm_num
        · have h1 : A047209.P980479515713272986.a 1 = 4 := by
            simp [A047209.P980479515713272986.a, SequenceMachineLib.rec_of_lt]
          rw [h1]
          norm_num
      · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
        have hlen : ([1, 4] : List ℕ).length ≤ m + 2 := by
          have hlen2 : ([1, 4] : List ℕ).length = 2 := rfl
          omega
        have hstep : A047209.P980479515713272986.a (m + 2) =
            A047209.P980479515713272986.a m + 5 := by
          simp only [A047209.P980479515713272986.a]
          rw [SequenceMachineLib.rec_of_le _ _ hlen]
          simp
        have hcast : ((A047209.P980479515713272986.a m + 5 : ℕ) : ℤ) =
            (A047209.P980479515713272986.a m : ℤ) + 5 := by
          simp
        rw [hstep, hcast, ih m (by omega)]
        have hrat : (((5 * (((m + 2 : ℕ) : ℤ) + 1) : ℤ) - 2 : ℚ) / 2) =
            (((5 * (m + 1) : ℤ) - 2 : ℚ) / 2) + ((5 : ℤ) : ℚ) := by
          push_cast
          ring
        rw [hrat, Int.floor_add_intCast]
  simp only [P1489556886948809795.a, A047209, SequenceMachineLib.memo_apply,
    Nat.add_sub_cancel]
  exact (key n).symm
