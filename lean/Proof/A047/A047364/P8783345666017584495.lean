import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[gcd(5, n%3)]-2` -/
theorem A047364.P8783345666017584495.correct : A047364.P8783345666017584495.Spec := by
  have hf : ∀ j : ℕ, P8783345666017584495.f1 j = Nat.gcd 5 (j % 3) := by
    intro j
    simp only [P8783345666017584495.f1, SequenceMachineLib.memo_apply]
  have hf0 : P8783345666017584495.f1 0 = 5 := by
    rw [hf 0]
    decide
  have hf1 : P8783345666017584495.f1 (0 + 1) = 1 := by
    rw [hf (0 + 1)]
    decide
  have hf2 : P8783345666017584495.f1 (0 + 1 + 1) = 1 := by
    rw [hf (0 + 1 + 1)]
    decide
  have hf3 : P8783345666017584495.f1 (0 + 1 + 1 + 1) = 5 := by
    rw [hf (0 + 1 + 1 + 1)]
    decide
  have hl0 : P8783345666017584495.a 0 = 3 := by
    simp only [P8783345666017584495.a, SequenceMachineLib.memo_apply]
    rw [Finset.sum_range_succ]
    simp only [Finset.range_zero, Finset.sum_empty, hf0, zero_add]
    norm_num
  have hl1 : P8783345666017584495.a 1 = 4 := by
    show P8783345666017584495.a (0 + 1) = 4
    simp only [P8783345666017584495.a, SequenceMachineLib.memo_apply]
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    simp only [Finset.range_zero, Finset.sum_empty, hf0, hf1, zero_add]
    norm_num
  have hl2 : P8783345666017584495.a 2 = 5 := by
    show P8783345666017584495.a (0 + 1 + 1) = 5
    simp only [P8783345666017584495.a, SequenceMachineLib.memo_apply]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    simp only [Finset.range_zero, Finset.sum_empty, hf0, hf1, hf2, zero_add]
    norm_num
  have hl3 : P8783345666017584495.a 3 = 10 := by
    show P8783345666017584495.a (0 + 1 + 1 + 1) = 10
    simp only [P8783345666017584495.a, SequenceMachineLib.memo_apply]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    simp only [Finset.range_zero, Finset.sum_empty, hf0, hf1, hf2, hf3, zero_add]
    norm_num
  have hr0 : A047364.P6091633767157942556.a 0 = 3 := by
    show SequenceMachineLib.rec ([3, 4, 5, 10] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 0 = 3
    rw [SequenceMachineLib.rec_of_lt (n := 0) ([3, 4, 5, 10] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (by decide)] <;> rfl
  have hr1 : A047364.P6091633767157942556.a 1 = 4 := by
    show SequenceMachineLib.rec ([3, 4, 5, 10] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 1 = 4
    rw [SequenceMachineLib.rec_of_lt (n := 1) ([3, 4, 5, 10] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (by decide)] <;> rfl
  have hr2 : A047364.P6091633767157942556.a 2 = 5 := by
    show SequenceMachineLib.rec ([3, 4, 5, 10] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 2 = 5
    rw [SequenceMachineLib.rec_of_lt (n := 2) ([3, 4, 5, 10] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (by decide)] <;> rfl
  have hr3 : A047364.P6091633767157942556.a 3 = 10 := by
    show SequenceMachineLib.rec ([3, 4, 5, 10] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 3 = 10
    rw [SequenceMachineLib.rec_of_lt (n := 3) ([3, 4, 5, 10] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (by decide)] <;> rfl
  have hLrec : ∀ n : ℕ, 4 ≤ n →
      P8783345666017584495.a n = P8783345666017584495.a (n - 1) + P8783345666017584495.a (n - 3) - P8783345666017584495.a (n - 4) := by
    intro n hn
    have hSn : (∑ j ∈ Finset.range (n + 1), P8783345666017584495.f1 j) =
        (∑ j ∈ Finset.range (n - 1 + 1), P8783345666017584495.f1 j) + P8783345666017584495.f1 n := by
      have e : n - 1 + 1 = n := by omega
      rw [e]
      exact Finset.sum_range_succ _ _
    have hSn3 : (∑ j ∈ Finset.range (n - 3 + 1), P8783345666017584495.f1 j) =
        (∑ j ∈ Finset.range (n - 4 + 1), P8783345666017584495.f1 j) + P8783345666017584495.f1 (n - 4 + 1) := by
      have e : n - 3 + 1 = n - 4 + 1 + 1 := by omega
      rw [e]
      exact Finset.sum_range_succ _ _
    have hfeq : P8783345666017584495.f1 n = P8783345666017584495.f1 (n - 4 + 1) := by
      rw [hf n, hf (n - 4 + 1)]
      have e : n % 3 = (n - 4 + 1) % 3 := by omega
      rw [e]
    have hSnZ : ((∑ j ∈ Finset.range (n + 1), P8783345666017584495.f1 j : ℕ) : ℤ) =
        ((∑ j ∈ Finset.range (n - 1 + 1), P8783345666017584495.f1 j : ℕ) : ℤ) + (P8783345666017584495.f1 n : ℤ) := by
      exact_mod_cast hSn
    have hSn3Z : ((∑ j ∈ Finset.range (n - 3 + 1), P8783345666017584495.f1 j : ℕ) : ℤ) =
        ((∑ j ∈ Finset.range (n - 4 + 1), P8783345666017584495.f1 j : ℕ) : ℤ) + (P8783345666017584495.f1 (n - 4 + 1) : ℤ) := by
      exact_mod_cast hSn3
    have hfZ : (P8783345666017584495.f1 n : ℤ) = (P8783345666017584495.f1 (n - 4 + 1) : ℤ) := by
      exact_mod_cast hfeq
    simp only [P8783345666017584495.a, SequenceMachineLib.memo_apply]
    omega
  have key_bound : ∀ N n : ℕ, n < N →
      A047364.P6091633767157942556.a n = P8783345666017584495.a n := by
    intro N
    induction N with
    | zero =>
      intro n hn
      omega
    | succ N IH =>
      intro n hn
      by_cases h4 : 4 ≤ n
      · have ih1 : SequenceMachineLib.rec ([3, 4, 5, 10] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n - 1) = P8783345666017584495.a (n - 1) := IH (n - 1) (by omega)
        have ih3 : SequenceMachineLib.rec ([3, 4, 5, 10] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n - 3) = P8783345666017584495.a (n - 3) := IH (n - 3) (by omega)
        have ih4 : SequenceMachineLib.rec ([3, 4, 5, 10] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n - 4) = P8783345666017584495.a (n - 4) := IH (n - 4) (by omega)
        have hlen : ([3, 4, 5, 10] : List ℤ).length ≤ n := by
          have hl4 : ([3, 4, 5, 10] : List ℤ).length = 4 := rfl
          rw [hl4]
          exact h4
        have e1 : n - 1 < n := by omega
        have e3 : n - 3 < n := by omega
        have e4 : n - 4 < n := by omega
        show SequenceMachineLib.rec ([3, 4, 5, 10] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) n = P8783345666017584495.a n
        rw [SequenceMachineLib.rec_of_le _ _ hlen]
        simp [e1, e3, e4]
        rw [ih1, ih3, ih4]
        exact (hLrec n h4).symm
      · have hlt : n < 4 := by omega
        interval_cases n <;> simp [hr0, hr1, hr2, hr3, hl0, hl1, hl2, hl3]
  intro n
  have key := key_bound (n + 1) n (by omega)
  show P8783345666017584495.a n = A047364.P6091633767157942556.a n
  exact key.symm
