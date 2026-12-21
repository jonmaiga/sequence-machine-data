import Prog.A010.A0101
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A010122: Continued fraction for sqrt(13): its head, then its partial denominators. -/
theorem A010122.anchor (n : ℕ) :
    (A010122 n : ℝ) = if n = 0 then (GenContFract.of (√13 : ℝ)).h else ((GenContFract.of (√13 : ℝ)).partDens.get? (n - 1)).getD 0 := by
  have hv : SequenceProof.SqrtCF.valid 13 3 [3, 1, 2, 1, 3] [4, 3, 3, 4, 1] = true := by decide +kernel
  rw [show (√13 : ℝ) = √((13 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.terms_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_terms (m := 3) (Ps := [3, 1, 2, 1, 3]) (Qs := [4, 3, 3, 4, 1]) (f := A010122) (K := 6) (L := 5)
    rfl (by norm_num) (by norm_num) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A010122, A010122.P5480577467905036549.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A010122, A010122.P5480577467905036549.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
