import Prog.A010.A0101
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A010174: Continued fraction for sqrt(108): its head, then its partial denominators. -/
theorem A010174.anchor (n : ℕ) :
    (A010174 n : ℝ) = if n = 0 then (GenContFract.of (√108 : ℝ)).h else ((GenContFract.of (√108 : ℝ)).partDens.get? (n - 1)).getD 0 := by
  have hv : SequenceProof.SqrtCF.valid 108 10 [10, 6, 3, 8, 8, 3, 6, 10] [8, 9, 11, 4, 11, 9, 8, 1] = true := by decide +kernel
  rw [show (√108 : ℝ) = √((108 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.terms_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_terms (m := 10) (Ps := [10, 6, 3, 8, 8, 3, 6, 10]) (Qs := [8, 9, 11, 4, 11, 9, 8, 1]) (f := A010174) (K := 9) (L := 8)
    rfl (by norm_num) (by norm_num) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A010174, A010174.P13678326852313186956.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A010174, A010174.P13678326852313186956.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
