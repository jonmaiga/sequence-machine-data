import Prog.A010.A0101
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A010173: Continued fraction for sqrt(107): its head, then its partial denominators. -/
theorem A010173.anchor (n : ℕ) :
    (A010173 n : ℝ) = if n = 0 then (GenContFract.of (√107 : ℝ)).h else ((GenContFract.of (√107 : ℝ)).partDens.get? (n - 1)).getD 0 := by
  have hv : SequenceProof.SqrtCF.valid 107 10 [10, 4, 9, 9, 4, 10] [7, 13, 2, 13, 7, 1] = true := by decide +kernel
  rw [show (√107 : ℝ) = √((107 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.terms_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_terms (m := 10) (Ps := [10, 4, 9, 9, 4, 10]) (Qs := [7, 13, 2, 13, 7, 1]) (f := A010173) (K := 7) (L := 6)
    rfl (by norm_num) (by norm_num) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A010173, A010173.P15317188474989129054.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A010173, A010173.P15317188474989129054.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
