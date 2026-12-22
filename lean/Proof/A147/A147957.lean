import Prog.A147.A1479
import Proof.Lib.LinRec

/-- A147957: a(n) = ((6 + sqrt(2))^n + (6 - sqrt(2))^n)/2 -/
theorem A147957.anchor (n : ℕ) :
    (A147957 n : ℝ) = ((6 + √2) ^ n + (6 - √2) ^ n) / 2 := by
  have hs : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have step : ∀ k, A147957.P15283061775637171330.a (k + 2) =
      12 * A147957.P15283061775637171330.a (k + 1) - 34 * A147957.P15283061775637171330.a k := by
    intro k
    unfold A147957.P15283061775637171330.a
    rw [SequenceMachineLib.rec_of_le (n := k + 2) _ _ (by simp)]
    simp only [show k + 2 - 1 < k + 2 by omega, show k + 2 - 2 < k + 2 by omega, show k + 1 < k + 2 by omega, show k < k + 2 by omega, show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega, ↓reduceIte]
  have v0 : A147957.P15283061775637171330.a 0 = 1 := by
    unfold A147957.P15283061775637171330.a
    rw [SequenceMachineLib.rec_of_lt (n := 0) _ _ (by simp)]
    rfl
  have v1 : A147957.P15283061775637171330.a 1 = 6 := by
    unfold A147957.P15283061775637171330.a
    rw [SequenceMachineLib.rec_of_lt (n := 1) _ _ (by simp)]
    rfl
  have hB : ∀ i, (A147957.P15283061775637171330.a i : ℝ) = ((6 + √2) ^ ((i)) + (6 - √2) ^ ((i))) / 2 := by
    intro i
    refine SequenceProof.eq_of_lags (fun i => (A147957.P15283061775637171330.a i : ℝ)) (fun i => ((6 + √2) ^ ((i)) + (6 - √2) ^ ((i))) / 2) [(12 : ℝ), (-34 : ℝ)] 2 (by simp)
      (fun m => ?_) (fun m => ?_) (fun i hi => ?_) i
    · have h0 := step (m)
      try simp only [add_assoc, Nat.reduceAdd] at h0
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      rw [h0]
      push_cast
      ring
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd, List.getD_cons_succ, List.getD_cons_zero, zero_add, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      linear_combination (1 * (((6 + √2) ^ ((m)) + (6 - √2) ^ ((m))) / 2)) * hs
    · interval_cases i <;> simp only [v0, v1] <;> first | (push_cast; ring_nf; done) | (push_cast; ring_nf; norm_num [hs]; done) | (field_simp; ring_nf; done) | (field_simp; ring_nf; norm_num [hs]; done)
  rw [A147957]
  rw [hB]
