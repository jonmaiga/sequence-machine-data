import Prog.A010.A0101
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A010137: Continued fraction for sqrt(47): its head, then its partial denominators. -/
theorem A010137.anchor (n : ℕ) :
    (A010137 n : ℝ) = if n = 0 then (GenContFract.of (√47 : ℝ)).h else ((GenContFract.of (√47 : ℝ)).partDens.get? (n - 1)).getD 0 := by
  have hv : SequenceProof.SqrtCF.valid 47 6 [6, 5, 5, 6] [11, 2, 11, 1] = true := by decide +kernel
  rw [show (√47 : ℝ) = √((47 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.terms_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_terms (m := 6) (Ps := [6, 5, 5, 6]) (Qs := [11, 2, 11, 1]) (f := A010137) (K := 5) (L := 4)
    rfl (by norm_num) (by norm_num) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A010137, A010137.P11023755221597904507.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A010137, A010137.P11023755221597904507.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
