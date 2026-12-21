import Prog.A040.A0409
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A040963: Continued fraction for sqrt(995): its head, then its partial denominators. -/
theorem A040963.anchor (n : ℕ) :
    (A040963 n : ℝ) = if n = 0 then (GenContFract.of (√995 : ℝ)).h else ((GenContFract.of (√995 : ℝ)).partDens.get? (n - 1)).getD 0 := by
  have hv : SequenceProof.SqrtCF.valid 995 31 [31, 3, 26, 29, 27, 30, 30, 27, 29, 26, 3, 31] [34, 29, 11, 14, 19, 5, 19, 14, 11, 29, 34, 1] = true := by decide +kernel
  rw [show (√995 : ℝ) = √((995 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.terms_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_terms (m := 31) (Ps := [31, 3, 26, 29, 27, 30, 30, 27, 29, 26, 3, 31]) (Qs := [34, 29, 11, 14, 19, 5, 19, 14, 11, 29, 34, 1]) (f := A040963) (K := 13) (L := 12)
    rfl (by norm_num) (by norm_num) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A040963, A040963.P1569205701450205742.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A040963, A040963.P1569205701450205742.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
