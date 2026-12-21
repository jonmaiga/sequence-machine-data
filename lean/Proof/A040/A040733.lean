import Prog.A040.A0407
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A040733: Continued fraction for sqrt(761): its head, then its partial denominators. -/
theorem A040733.anchor (n : ℕ) :
    (A040733 n : ℝ) = if n = 0 then (GenContFract.of (√761 : ℝ)).h else ((GenContFract.of (√761 : ℝ)).partDens.get? (n - 1)).getD 0 := by
  have hv : SequenceProof.SqrtCF.valid 761 27 [27, 5, 18, 20, 18, 5, 27] [32, 23, 19, 19, 23, 32, 1] = true := by decide +kernel
  rw [show (√761 : ℝ) = √((761 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.terms_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_terms (m := 27) (Ps := [27, 5, 18, 20, 18, 5, 27]) (Qs := [32, 23, 19, 19, 23, 32, 1]) (f := A040733) (K := 8) (L := 7)
    rfl (by norm_num) (by norm_num) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A040733, A040733.P3476283301075435350.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A040733, A040733.P3476283301075435350.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
