import Prog.A040.A0400
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A040056: Continued fraction for sqrt(65): its head, then its partial denominators. -/
theorem A040056.anchor (n : ℕ) :
    (A040056 n : ℝ) = if n = 0 then (GenContFract.of (√65 : ℝ)).h else ((GenContFract.of (√65 : ℝ)).partDens.get? (n - 1)).getD 0 := by
  have hv : SequenceProof.SqrtCF.valid 65 8 [8] [1] = true := by decide +kernel
  rw [show (√65 : ℝ) = √((65 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.terms_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_terms (m := 8) (Ps := [8]) (Qs := [1]) (f := A040056) (K := 2) (L := 1)
    rfl (by norm_num) (by norm_num) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A040056, A040056.P1465305258344386388.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A040056, A040056.P1465305258344386388.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
