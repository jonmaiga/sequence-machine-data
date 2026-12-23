import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[or(1, n+2)-n]+n` -/
theorem A047280.P13222221842453652365.correct : A047280.P13222221842453652365.Spec := by
  intro n
  have hdiv_lor : ∀ a b : ℕ, (a ||| b) / 2 = a / 2 ||| b / 2 := by
    intro a b
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_lor, ← Nat.testBit_succ]
  have hlor_even : ∀ k, Nat.lor 1 (2 * k) = 2 * k + 1 := by
    intro k
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero => simp [Nat.testBit_lor]
    | succ i =>
      have d1 : (2 * k) / 2 = k := by omega
      have d2 : (2 * k + 1) / 2 = k := by omega
      simp [Nat.testBit_lor, Nat.testBit_succ, d1, d2, hdiv_lor]
  have hlor_odd : ∀ k, Nat.lor 1 (2 * k + 1) = 2 * k + 1 := by
    intro k
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero => simp [Nat.testBit_lor]
    | succ i =>
      have d1 : (2 * k + 1) / 2 = k := by omega
      simp [Nat.testBit_lor, Nat.testBit_succ, d1, hdiv_lor]
  have hf_even : ∀ t, P13222221842453652365.f1 (2 * t) = 3 := by
    intro t
    have hlor : Nat.lor 1 (2 * t + 2) = 2 * t + 3 := by
      have h := hlor_even (t + 1)
      rw [show 2 * t + 2 = 2 * (t + 1) by ring, h]
      ring
    show (Nat.lor 1 (2 * t + 2) : ℤ) - ((2 * t : ℕ) : ℤ) = 3
    rw [hlor]
    push_cast
    ring
  have hf_odd : ∀ t, P13222221842453652365.f1 (2 * t + 1) = 2 := by
    intro t
    have hlor : Nat.lor 1 (2 * t + 1 + 2) = 2 * t + 1 + 2 := by
      have h := hlor_odd (t + 1)
      rw [show 2 * t + 1 + 2 = 2 * (t + 1) + 1 by ring]
      exact h
    show (Nat.lor 1 (2 * t + 1 + 2) : ℤ) - ((2 * t + 1 : ℕ) : ℤ) = 2
    rw [hlor]
    push_cast
    ring
  have hf_pair : ∀ k, P13222221842453652365.f1 k + P13222221842453652365.f1 (k + 1) = 5 := by
    intro k
    rcases Nat.even_or_odd k with ⟨t, ht⟩ | ⟨t, ht⟩
    · have hk : k = 2 * t := by omega
      rw [hk, hf_even t, hf_odd t]
      norm_num
    · have hk : k = 2 * t + 1 := ht
      rw [hk, hf_odd t, show 2 * t + 1 + 1 = 2 * (t + 1) by ring, hf_even (t + 1)]
      norm_num
  have hL : ∀ m, P13222221842453652365.a m =
      (∑ j ∈ Finset.range (m + 1), P13222221842453652365.f1 j) + (m : ℤ) := by
    intro m
    simp only [P13222221842453652365.a, SequenceMachineLib.memo_apply]
  have hLsucc : ∀ m, P13222221842453652365.a (m + 1) =
      P13222221842453652365.a m + P13222221842453652365.f1 (m + 1) + 1 := by
    intro m
    rw [hL (m + 1), hL m, Finset.sum_range_succ]
    push_cast
    ring
  have hB0 : P12146941231578351570.a 0 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([3] : List ℤ)
      (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 5) (n := 0) (by decide)
    simpa [P12146941231578351570.a] using h
  have hBsucc : ∀ m, P12146941231578351570.a (m + 1) =
      7 * (((m : ℤ) + 1) + 1) - P12146941231578351570.a m - 5 := by
    intro m
    have hlen : ([3] : List ℤ).length ≤ m + 1 := by
      show 1 ≤ m + 1
      omega
    have hlt : m < m + 1 := by omega
    have h := SequenceMachineLib.rec_of_le ([3] : List ℤ)
      (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 5) (n := m + 1) hlen
    simpa [P12146941231578351570.a, hlt] using h
  have hL0 : P13222221842453652365.a 0 = 3 := by
    rw [hL 0]
    simp [hf_even 0]
  have hB1 : P12146941231578351570.a 1 = 6 := by
    simpa [hB0] using hBsucc 0
  have hL1 : P13222221842453652365.a 1 = 6 := by
    simpa [hL0, hf_odd 0] using hLsucc 0
  have key : ∀ m, P13222221842453652365.a m = P12146941231578351570.a m := by
    intro m
    refine Nat.strong_induction_on m ?_
    intro m ih
    by_cases hm0 : m = 0
    · subst hm0
      rw [hL0, hB0]
    by_cases hm1 : m = 1
    · subst hm1
      rw [hL1, hB1]
    obtain ⟨k, hk⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
    subst hk
    have ihk := ih k (by omega)
    have h1eq := hLsucc k
    have h2eq := hLsucc (k + 1)
    rw [show k + 1 + 1 = k + 2 by ring] at h2eq
    have hb1 := hBsucc k
    have hb2 := hBsucc (k + 1)
    rw [show k + 1 + 1 = k + 2 by ring] at hb2
    have hp := hf_pair (k + 1)
    push_cast at hb1 hb2
    linarith
  show P13222221842453652365.a n = P12146941231578351570.a n
  exact key n
