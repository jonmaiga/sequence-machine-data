import Prog.A010.A0101
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A010126: Continued fraction for sqrt(22): its head, then its partial denominators. -/
theorem A010126.anchor (n : ℕ) :
    (A010126 n : ℝ) = if n = 0 then (GenContFract.of (√22 : ℝ)).h else ((GenContFract.of (√22 : ℝ)).partDens.get? (n - 1)).getD 0 := by
  have hv : SequenceProof.SqrtCF.valid 22 4 [4, 2, 4, 4, 2, 4] [6, 3, 2, 3, 6, 1] = true := by decide +kernel
  rw [show (√22 : ℝ) = √((22 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.terms_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_terms (m := 4) (Ps := [4, 2, 4, 4, 2, 4]) (Qs := [6, 3, 2, 3, 6, 1]) (f := A010126) (K := 7) (L := 6)
    rfl (by norm_num) (by norm_num) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A010126, A010126.P745380828952592399.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A010126, A010126.P745380828952592399.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
