import Prog.A040.A0409
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A040953: Continued fraction for sqrt(985): its head, then its partial denominators. -/
theorem A040953.anchor (n : ℕ) :
    (A040953 n : ℝ) = if n = 0 then (GenContFract.of (√985 : ℝ)).h else ((GenContFract.of (√985 : ℝ)).partDens.get? (n - 1)).getD 0 := by
  have hv : SequenceProof.SqrtCF.valid 985 31 [31, 17, 12, 17, 31] [24, 29, 29, 24, 1] = true := by decide +kernel
  rw [show (√985 : ℝ) = √((985 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.terms_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_terms (m := 31) (Ps := [31, 17, 12, 17, 31]) (Qs := [24, 29, 29, 24, 1]) (f := A040953) (K := 6) (L := 5)
    rfl (by norm_num) (by norm_num) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A040953, A040953.P14217446970753609062.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A040953, A040953.P14217446970753609062.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
