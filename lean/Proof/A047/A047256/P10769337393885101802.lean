import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `n-floor((2-a(n-1))/6)` with `a(0)=0` -/
theorem A047256.P10769337393885101802.correct : A047256.P10769337393885101802.Spec := by
  have hformula : ∀ m : ℕ, A047256 (m + 1) = (m : ℤ) + ⌊((m : ℚ) + 1) / 5⌋ := by
    intro m
    simp only [A047256, A047256.P10615447941484584023.a,
      SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
    push_cast
    ring
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    by_cases hn : n = 0
    · subst hn
      have h0 : P10769337393885101802.a 0 = 0 := by
        simp [P10769337393885101802.a, SequenceMachineLib.rec_of_lt]
      have hf0 : ⌊(((0 : ℕ) : ℚ) + 1) / 5⌋ = (0 : ℤ) := by
        rw [Int.floor_eq_iff]
        constructor <;> norm_num
      rw [h0, hformula 0, hf0]
      simp
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have ih := IH m (by omega)
      rw [hformula m] at ih
      have hle : ([(0 : ℤ)] : List ℤ).length ≤ m + 1 := by
        show 1 ≤ m + 1
        omega
      have hL : P10769337393885101802.a (m + 1) =
          ((m + 1 : ℕ) : ℤ) - ⌊(2 - (P10769337393885101802.a m : ℚ)) / 6⌋ := by
        unfold P10769337393885101802.a
        rw [SequenceMachineLib.rec_of_le _ _ hle]
        simp
      rw [hL, hformula (m + 1), ih]
      push_cast
      obtain ⟨q, r, hr, hm⟩ : ∃ q r, r < 5 ∧ m = 5 * q + r :=
        ⟨m / 5, m % 5, Nat.mod_lt m (by norm_num), (Nat.div_add_mod m 5).symm⟩
      have hmq : (m : ℚ) = 5 * (q : ℚ) + (r : ℚ) := by
        rw [hm]
        push_cast
        ring
      interval_cases r
      · have hf1 : ⌊((m : ℚ) + 1) / 5⌋ = (q : ℤ) := by
          rw [Int.floor_eq_iff, hmq]
          constructor <;> push_cast <;> linarith
        have hf2 : ⌊((m : ℚ) + 1 + 1) / 5⌋ = (q : ℤ) := by
          rw [Int.floor_eq_iff, hmq]
          constructor <;> push_cast <;> linarith
        have hf3 : ⌊(2 - ((m : ℚ) + (⌊((m : ℚ) + 1) / 5⌋ : ℚ))) / 6⌋ = -(q : ℤ) := by
          rw [hf1, Int.floor_eq_iff, hmq]
          constructor <;> push_cast <;> linarith
        rw [hf3, hf2]
        push_cast
        ring
      · have hf1 : ⌊((m : ℚ) + 1) / 5⌋ = (q : ℤ) := by
          rw [Int.floor_eq_iff, hmq]
          constructor <;> push_cast <;> linarith
        have hf2 : ⌊((m : ℚ) + 1 + 1) / 5⌋ = (q : ℤ) := by
          rw [Int.floor_eq_iff, hmq]
          constructor <;> push_cast <;> linarith
        have hf3 : ⌊(2 - ((m : ℚ) + (⌊((m : ℚ) + 1) / 5⌋ : ℚ))) / 6⌋ = -(q : ℤ) := by
          rw [hf1, Int.floor_eq_iff, hmq]
          constructor <;> push_cast <;> linarith
        rw [hf3, hf2]
        push_cast
        ring
      · have hf1 : ⌊((m : ℚ) + 1) / 5⌋ = (q : ℤ) := by
          rw [Int.floor_eq_iff, hmq]
          constructor <;> push_cast <;> linarith
        have hf2 : ⌊((m : ℚ) + 1 + 1) / 5⌋ = (q : ℤ) := by
          rw [Int.floor_eq_iff, hmq]
          constructor <;> push_cast <;> linarith
        have hf3 : ⌊(2 - ((m : ℚ) + (⌊((m : ℚ) + 1) / 5⌋ : ℚ))) / 6⌋ = -(q : ℤ) := by
          rw [hf1, Int.floor_eq_iff, hmq]
          constructor <;> push_cast <;> linarith
        rw [hf3, hf2]
        push_cast
        ring
      · have hf1 : ⌊((m : ℚ) + 1) / 5⌋ = (q : ℤ) := by
          rw [Int.floor_eq_iff, hmq]
          constructor <;> push_cast <;> linarith
        have hf2 : ⌊((m : ℚ) + 1 + 1) / 5⌋ = (q : ℤ) + 1 := by
          rw [Int.floor_eq_iff, hmq]
          constructor <;> push_cast <;> linarith
        have hf3 : ⌊(2 - ((m : ℚ) + (⌊((m : ℚ) + 1) / 5⌋ : ℚ))) / 6⌋ = -(q : ℤ) - 1 := by
          rw [hf1, Int.floor_eq_iff, hmq]
          constructor <;> push_cast <;> linarith
        rw [hf3, hf2]
        push_cast
        ring
      · have hf1 : ⌊((m : ℚ) + 1) / 5⌋ = (q : ℤ) + 1 := by
          rw [Int.floor_eq_iff, hmq]
          constructor <;> push_cast <;> linarith
        have hf2 : ⌊((m : ℚ) + 1 + 1) / 5⌋ = (q : ℤ) + 1 := by
          rw [Int.floor_eq_iff, hmq]
          constructor <;> push_cast <;> linarith
        have hf3 : ⌊(2 - ((m : ℚ) + (⌊((m : ℚ) + 1) / 5⌋ : ℚ))) / 6⌋ = -(q : ℤ) - 1 := by
          rw [hf1, Int.floor_eq_iff, hmq]
          constructor <;> push_cast <;> linarith
        rw [hf3, hf2]
        push_cast
        ring
