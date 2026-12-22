import Prog.A041.A0417
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A041740: Numerators of continued fraction convergents to sqrt(390). -/
theorem A041740.anchor (n : ℕ) :
    (A041740 n : ℝ) = (GenContFract.of (√390 : ℝ)).nums n := by
  have hv : SequenceProof.SqrtCF.valid 390 19 [19, 10, 10, 19] [29, 10, 29, 1] = true := by decide +kernel
  rw [show (√390 : ℝ) = √((390 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.nums_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 19) (Ps := [19, 10, 10, 19]) (Qs := [29, 10, 29, 1]) (f := A041740) (u0 := 1) (u1 := 19)
    (s := 1) (K := 8) (L := 4) (L2 := 8) (t := 158) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041740, A041740.P5937007704467161710.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A041740, A041740.P5937007704467161710.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
