import Prog.A010.A0101
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A010131: Continued fraction for sqrt(33): its head, then its partial denominators. -/
theorem A010131.anchor (n : ℕ) :
    (A010131 n : ℝ) = if n = 0 then (GenContFract.of (√33 : ℝ)).h else ((GenContFract.of (√33 : ℝ)).partDens.get? (n - 1)).getD 0 := by
  have hv : SequenceProof.SqrtCF.valid 33 5 [5, 3, 3, 5] [8, 3, 8, 1] = true := by decide +kernel
  rw [show (√33 : ℝ) = √((33 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.terms_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_terms (m := 5) (Ps := [5, 3, 3, 5]) (Qs := [8, 3, 8, 1]) (f := A010131) (K := 5) (L := 4)
    rfl (by norm_num) (by norm_num) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A010131, A010131.P15509222145912144506.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A010131, A010131.P15509222145912144506.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
