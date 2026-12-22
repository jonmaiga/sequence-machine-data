import Prog.A040.A0405
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A040506: Continued fraction for sqrt(530): its head, then its partial denominators. -/
theorem A040506.anchor (n : ℕ) :
    (A040506 n : ℝ) = if n = 0 then (GenContFract.of (√530 : ℝ)).h else ((GenContFract.of (√530 : ℝ)).partDens.get? (n - 1)).getD 0 := by
  have hv : SequenceProof.SqrtCF.valid 530 23 [23] [1] = true := by decide +kernel
  rw [show (√530 : ℝ) = √((530 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.terms_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_terms (m := 23) (Ps := [23]) (Qs := [1]) (f := A040506) (K := 2) (L := 1)
    rfl (by norm_num) (by norm_num) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A040506, A040506.P585704342696849481.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A040506, A040506.P585704342696849481.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
