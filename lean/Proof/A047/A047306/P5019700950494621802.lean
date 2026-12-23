import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `ogf((2x+x^2+x^3+x^4+x^5+x^6)/(1-x-x^6+x^7))` -/
theorem A047306.P5019700950494621802.correct : A047306.P5019700950494621802.Spec := by
  show ∀ n, P5019700950494621802.a n = A047306 (n + 1)
  have ha : ∀ k : ℕ, P5019700950494621802.a k =
      SequenceMachineLib.ogf [0, 2, 1, 1, 1, 1, 1] [1, -1, 0, 0, 0, 0, -1, 1] k := by
    intro k
    simp [P5019700950494621802.a]
  have hform : ∀ k : ℕ, A047306 (k + 1) =
      ((k : ℤ) + 1) + ⌊(((k : ℤ) - 1 : ℚ) / 6)⌋ := by
    intro k
    simp [A047306, A047306.P11163622498851156011.a]
  have h6 : ∀ k : ℕ, A047306 ((k + 6) + 1) = A047306 (k + 1) + 7 := by
    intro k
    rw [hform (k + 6), hform k]
    have hshift : ⌊((((k + 6 : ℕ) : ℤ) - 1 : ℚ) / 6)⌋ =
        ⌊(((k : ℤ) - 1 : ℚ) / 6)⌋ + 1 := by
      have e : ((((k + 6 : ℕ) : ℤ) - 1 : ℚ) / 6) =
          (((k : ℤ) - 1 : ℚ) / 6) + 1 := by
        push_cast
        ring
      rw [e]
      simp
    rw [hshift]
    push_cast
    ring
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < 7
    · interval_cases n <;> rw [ha, SequenceMachineLib.ogf_apply] <;> simp only [← ha] <;>
        simp [Finset.sum_range_succ, List.getD, ih] <;>
        norm_num [A047306, A047306.P11163622498851156011.a]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
      have hL : P5019700950494621802.a (m + 7) =
          P5019700950494621802.a (m + 6) + P5019700950494621802.a (m + 1) -
            P5019700950494621802.a m := by
        simp only [P5019700950494621802.a, SequenceMachineLib.memo_apply]
        rw [SequenceMachineLib.ogf_eq_lags [0, 2, 1, 1, 1, 1, 1]
          [1, -1, 0, 0, 0, 0, -1, 1] (m + 7)
          (by show 7 ≤ m + 7; omega) (by show 8 ≤ m + 7 + 1; omega)]
        have hlen : ([1, -1, 0, 0, 0, 0, -1, 1] : List ℤ).length - 1 = 7 := rfl
        rw [hlen]
        simp [Finset.sum_range_succ, List.getD] <;> ring_nf
      have e1 : A047306 (m + 6 + 1) = A047306 (m + 1) + 7 := h6 m
      have e2 : A047306 (m + 7 + 1) = A047306 (m + 1 + 1) + 7 := h6 (m + 1)
      rw [hL, ih (m + 6) (by omega), ih (m + 1) (by omega), ih m (by omega), e1, e2]
      ring
