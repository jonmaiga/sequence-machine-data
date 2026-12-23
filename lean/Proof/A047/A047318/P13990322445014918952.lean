import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `floor(∑[7-a(n-1)]/3)` with `a(0)=1, a(1)=4` -/
theorem A047318.P13990322445014918952.correct : A047318.P13990322445014918952.Spec := by
  unfold P13990322445014918952.Spec
  intro n
  have hf0 : P13990322445014918952.f1 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 4] : List ℤ) (fun n f1 => 7 - f1 (n - 1)) (show (0 : ℕ) < ([1, 4] : List ℤ).length by decide)
    simpa [P13990322445014918952.f1] using h
  have hf1 : P13990322445014918952.f1 1 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 4] : List ℤ) (fun n f1 => 7 - f1 (n - 1)) (show (1 : ℕ) < ([1, 4] : List ℤ).length by decide)
    simpa [P13990322445014918952.f1] using h
  have hf_step : ∀ k : ℕ, 2 ≤ k → P13990322445014918952.f1 k = 7 - P13990322445014918952.f1 (k - 1) := by
    intro k hk
    have h := SequenceMachineLib.rec_of_le ([1, 4] : List ℤ) (fun n f1 => 7 - f1 (n - 1)) (show ([1, 4] : List ℤ).length ≤ k by simpa using hk)
    simp [show k - 1 < k by omega] at h
    exact h
  have hf2 : P13990322445014918952.f1 2 = 3 := by
    simpa [hf1] using hf_step 2 (by norm_num)
  have hf3 : P13990322445014918952.f1 3 = 4 := by
    simpa [hf2] using hf_step 3 (by norm_num)
  have hf4 : P13990322445014918952.f1 4 = 3 := by
    simpa [hf3] using hf_step 4 (by norm_num)
  have hf5 : P13990322445014918952.f1 5 = 4 := by
    simpa [hf4] using hf_step 5 (by norm_num)
  have hsum6 : ∀ k : ℕ, (∑ j ∈ Finset.range (k + 1 + 1 + 1 + 1 + 1 + 1 + 1), P13990322445014918952.f1 j) = (∑ j ∈ Finset.range (k + 1), P13990322445014918952.f1 j) + 21 := by
    intro k
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    have h2 := hf_step (k + 1 + 1) (by omega)
    have h4 := hf_step (k + 1 + 1 + 1 + 1) (by omega)
    have h6 := hf_step (k + 1 + 1 + 1 + 1 + 1 + 1) (by omega)
    rw [show k + 1 + 1 - 1 = k + 1 by omega] at h2
    rw [show k + 1 + 1 + 1 + 1 - 1 = k + 1 + 1 + 1 by omega] at h4
    rw [show k + 1 + 1 + 1 + 1 + 1 + 1 - 1 = k + 1 + 1 + 1 + 1 + 1 by omega] at h6
    rw [h2, h4, h6]
    ring
  have hfloor21 : ∀ s : ℤ, ⌊(((s + 21 : ℤ) : ℚ) / 3)⌋ = ⌊((s : ℚ) / 3)⌋ + 7 := by
    intro s
    have hrat : (((s + 21 : ℤ) : ℚ) / 3) = ((s : ℚ) / 3) + ((7 : ℤ) : ℚ) := by
      push_cast
      ring
    rw [hrat, Int.floor_add_intCast]
  have hb_eq : ∀ t : ℕ, A047318 (t + 1) = (t : ℤ) + 1 + ⌊((t : ℤ) - 3 : ℚ) / 6⌋ := by
    intro t
    simp [A047318, A047318.P2905461629642307148.a]
  have main : ∀ n, P13990322445014918952.a n = A047318 (n + 1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n < 6
      · interval_cases n <;> simp [P13990322445014918952.a, A047318, A047318.P2905461629642307148.a, Finset.sum_range_succ, hf0, hf1, hf2, hf3, hf4, hf5] <;> norm_num
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
        have ih6 := ih m (by omega)
        have ha6 : P13990322445014918952.a (m + 6) = P13990322445014918952.a m + 7 := by
          simp only [P13990322445014918952.a, SequenceMachineLib.memo_apply]
          rw [show m + 6 + 1 = m + 1 + 1 + 1 + 1 + 1 + 1 + 1 by ring, hsum6 m, hfloor21]
        have hb6 : A047318 (m + 6 + 1) = A047318 (m + 1) + 7 := by
          rw [hb_eq (m + 6), hb_eq m]
          have hrat : ((((m + 6 : ℕ) : ℤ) - 3 : ℚ) / 6) = (((m : ℤ) - 3 : ℚ) / 6) + 1 := by
            push_cast
            ring
          rw [hrat, Int.floor_add_one]
          push_cast
          ring
        rw [ha6, hb6, ih6]
  exact main n
