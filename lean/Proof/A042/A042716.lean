import Prog.A042.A0427
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A042716: Numerators of continued fraction convergents to sqrt(888). -/
theorem A042716.anchor (n : ℕ) :
    (A042716 n : ℝ) = (GenContFract.of (√888 : ℝ)).nums n := by
  have hv : SequenceProof.SqrtCF.valid 888 29 [29, 18, 18, 29] [47, 12, 47, 1] = true := by decide +kernel
  rw [show (√888 : ℝ) = √((888 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.nums_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 29) (Ps := [29, 18, 18, 29]) (Qs := [47, 12, 47, 1]) (f := A042716) (u0 := 1) (u1 := 29)
    (s := 1) (K := 8) (L := 4) (L2 := 8) (t := 298) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A042716, A042716.P9556483871126064077.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A042716, A042716.P9556483871126064077.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
