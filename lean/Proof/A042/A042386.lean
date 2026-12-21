import Prog.A042.A0423
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A042386: Numerators of continued fraction convergents to sqrt(720). -/
theorem A042386.anchor (n : ℕ) :
    (A042386 n : ℝ) = (GenContFract.of (√720 : ℝ)).nums n := by
  have hv : SequenceProof.SqrtCF.valid 720 26 [26, 18, 18, 26] [44, 9, 44, 1] = true := by decide +kernel
  rw [show (√720 : ℝ) = √((720 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.nums_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 26) (Ps := [26, 18, 18, 26]) (Qs := [44, 9, 44, 1]) (f := A042386) (u0 := 1) (u1 := 26)
    (s := 1) (K := 8) (L := 4) (L2 := 8) (t := 322) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A042386, A042386.P9821975407807383547.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A042386, A042386.P9821975407807383547.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
