import Prog.A010.A0101
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A010181: Continued fraction for sqrt(116): its head, then its partial denominators. -/
theorem A010181.anchor (n : ℕ) :
    (A010181 n : ℝ) = if n = 0 then (GenContFract.of (√116 : ℝ)).h else ((GenContFract.of (√116 : ℝ)).partDens.get? (n - 1)).getD 0 := by
  have hv : SequenceProof.SqrtCF.valid 116 10 [10, 6, 9, 5, 8, 8, 5, 9, 6, 10] [16, 5, 7, 13, 4, 13, 7, 5, 16, 1] = true := by decide +kernel
  rw [show (√116 : ℝ) = √((116 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.terms_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_terms (m := 10) (Ps := [10, 6, 9, 5, 8, 8, 5, 9, 6, 10]) (Qs := [16, 5, 7, 13, 4, 13, 7, 5, 16, 1]) (f := A010181) (K := 11) (L := 10)
    rfl (by norm_num) (by norm_num) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A010181, A010181.P11185727114593998007.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A010181, A010181.P11185727114593998007.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
