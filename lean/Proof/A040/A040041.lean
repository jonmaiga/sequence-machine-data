import Prog.A040.A0400
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A040041: Continued fraction for sqrt(48): its head, then its partial denominators. -/
theorem A040041.anchor (n : ℕ) :
    (A040041 n : ℝ) = if n = 0 then (GenContFract.of (√48 : ℝ)).h else ((GenContFract.of (√48 : ℝ)).partDens.get? (n - 1)).getD 0 := by
  have hv : SequenceProof.SqrtCF.valid 48 6 [6, 6] [12, 1] = true := by decide +kernel
  rw [show (√48 : ℝ) = √((48 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.terms_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_terms (m := 6) (Ps := [6, 6]) (Qs := [12, 1]) (f := A040041) (K := 3) (L := 2)
    rfl (by norm_num) (by norm_num) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A040041, A040041.P7803932193013282299.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A040041, A040041.P7803932193013282299.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
