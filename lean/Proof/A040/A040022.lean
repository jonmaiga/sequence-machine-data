import Prog.A040.A0400
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A040022: Continued fraction for sqrt(28): its head, then its partial denominators. -/
theorem A040022.anchor (n : ℕ) :
    (A040022 n : ℝ) = if n = 0 then (GenContFract.of (√28 : ℝ)).h else ((GenContFract.of (√28 : ℝ)).partDens.get? (n - 1)).getD 0 := by
  have hv : SequenceProof.SqrtCF.valid 28 5 [5, 4, 4, 5] [3, 4, 3, 1] = true := by decide +kernel
  rw [show (√28 : ℝ) = √((28 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.terms_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_terms (m := 5) (Ps := [5, 4, 4, 5]) (Qs := [3, 4, 3, 1]) (f := A040022) (K := 5) (L := 4)
    rfl (by norm_num) (by norm_num) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A040022, A040022.P5528111216313667957.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A040022, A040022.P5528111216313667957.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
