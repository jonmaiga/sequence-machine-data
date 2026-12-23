import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `A047305(n+1)-2` -/
theorem A047337.P12100961370056407043.correct : A047337.P12100961370056407043.Spec := by
  intro n
  have hb0 : SequenceMachineLib.ogf [2, 1, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 0 = 2 := by
    simp [SequenceMachineLib.ogf_zero]
  have hb1 : SequenceMachineLib.ogf [2, 1, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 1 = 3 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hb0]
  have hb2 : SequenceMachineLib.ogf [2, 1, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 2 = 4 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hb0, hb1]
  have hb3 : SequenceMachineLib.ogf [2, 1, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 3 = 5 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hb0, hb1, hb2]
  have hb4 : SequenceMachineLib.ogf [2, 1, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 4 = 6 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hb0, hb1, hb2, hb3]
  have hb5 : SequenceMachineLib.ogf [2, 1, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 5 = 9 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hb0, hb1, hb2, hb3, hb4]
  have hshift : ∀ k : ℕ,
      ⌊(7 : ℚ) / 6 * (⌊6 * ((k + 5 : ℕ) : ℚ) / 5⌋ : ℚ)⌋ =
        ⌊(7 : ℚ) / 6 * (⌊6 * (k : ℚ) / 5⌋ : ℚ)⌋ + 7 := by
    intro k
    have h1 : ⌊6 * ((k + 5 : ℕ) : ℚ) / 5⌋ = ⌊6 * (k : ℚ) / 5⌋ + 6 := by
      have e : 6 * ((k + 5 : ℕ) : ℚ) / 5 = 6 * (k : ℚ) / 5 + ((6 : ℤ) : ℚ) := by
        push_cast
        ring
      rw [e]
      simp
    rw [h1]
    have e2 : (7 : ℚ) / 6 * ((⌊6 * (k : ℚ) / 5⌋ + 6 : ℤ) : ℚ) =
        (7 : ℚ) / 6 * (⌊6 * (k : ℚ) / 5⌋ : ℚ) + ((7 : ℤ) : ℚ) := by
      push_cast
      ring
    rw [e2]
    simp
  have key : ∀ m : ℕ,
      SequenceMachineLib.ogf [2, 1, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] m - 2 =
        ⌊(7 : ℚ) / 6 * (⌊6 * (m : ℚ) / 5⌋ : ℚ)⌋ := by
    intro m
    refine Nat.strong_induction_on m ?_
    intro m IH
    by_cases hm : m < 6
    · interval_cases m <;> simp only [hb0, hb1, hb2, hb3, hb4, hb5] <;> try norm_num <;> decide
    · have hm6 : 6 ≤ m := by omega
      have hrec : SequenceMachineLib.ogf [2, 1, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] m =
          SequenceMachineLib.ogf [2, 1, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] (m - 1) +
            SequenceMachineLib.ogf [2, 1, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] (m - 5) -
            SequenceMachineLib.ogf [2, 1, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] (m - 6) := by
        rw [SequenceMachineLib.ogf_eq_lags [2, 1, 1, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] m
          (by show 6 ≤ m; omega) (by show 7 ≤ m + 1; omega)]
        simp [Finset.sum_range_succ] <;> ring
      have ht5 := hshift (m - 5)
      rw [show m - 5 + 5 = m by omega] at ht5
      have ht6 := hshift (m - 6)
      rw [show m - 6 + 5 = m - 1 by omega] at ht6
      linarith [hrec, ht5, ht6, IH (m - 1) (by omega), IH (m - 5) (by omega),
        IH (m - 6) (by omega)]
  exact key n
