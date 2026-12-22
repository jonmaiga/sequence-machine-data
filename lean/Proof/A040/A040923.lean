import Prog.A040.A0409
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A040923: Continued fraction for sqrt(954): its head, then its partial denominators. -/
theorem A040923.anchor (n : ℕ) :
    (A040923 n : ℝ) = if n = 0 then (GenContFract.of (√954 : ℝ)).h else ((GenContFract.of (√954 : ℝ)).partDens.get? (n - 1)).getD 0 := by
  have hv : SequenceProof.SqrtCF.valid 954 30 [30, 24, 25, 22, 28, 23, 27, 27, 23, 28, 22, 25, 24, 30] [54, 7, 47, 10, 17, 25, 9, 25, 17, 10, 47, 7, 54, 1] = true := by decide +kernel
  rw [show (√954 : ℝ) = √((954 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.terms_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_terms (m := 30) (Ps := [30, 24, 25, 22, 28, 23, 27, 27, 23, 28, 22, 25, 24, 30]) (Qs := [54, 7, 47, 10, 17, 25, 9, 25, 17, 10, 47, 7, 54, 1]) (f := A040923) (K := 15) (L := 14)
    rfl (by norm_num) (by norm_num) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A040923, A040923.P16373884863386675841.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A040923, A040923.P16373884863386675841.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
