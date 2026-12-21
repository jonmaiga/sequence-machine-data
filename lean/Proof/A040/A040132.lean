import Prog.A040.A0401
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A040132: Continued fraction for sqrt(145): its head, then its partial denominators. -/
theorem A040132.anchor (n : ℕ) :
    (A040132 n : ℝ) = if n = 0 then (GenContFract.of (√145 : ℝ)).h else ((GenContFract.of (√145 : ℝ)).partDens.get? (n - 1)).getD 0 := by
  have hv : SequenceProof.SqrtCF.valid 145 12 [12] [1] = true := by decide +kernel
  rw [show (√145 : ℝ) = √((145 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.terms_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_terms (m := 12) (Ps := [12]) (Qs := [1]) (f := A040132) (K := 2) (L := 1)
    rfl (by norm_num) (by norm_num) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A040132, A040132.P8934197862069088180.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A040132, A040132.P8934197862069088180.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
