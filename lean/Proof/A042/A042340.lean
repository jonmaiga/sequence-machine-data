import Prog.A042.A0423
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A042340: Numerators of continued fraction convergents to sqrt(697). -/
theorem A042340.anchor (n : ℕ) :
    (A042340 n : ℝ) = (GenContFract.of (√697 : ℝ)).nums n := by
  have hv : SequenceProof.SqrtCF.valid 697 26 [26, 16, 26] [21, 21, 1] = true := by decide +kernel
  rw [show (√697 : ℝ) = √((697 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.nums_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 26) (Ps := [26, 16, 26]) (Qs := [21, 21, 1]) (f := A042340) (u0 := 1) (u1 := 26)
    (s := 1) (K := 6) (L := 3) (L2 := 6) (t := 264) (d := -1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A042340, A042340.P5915047499524835217.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A042340, A042340.P5915047499524835217.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
