import Prog.A041.A0415
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A041593: Denominators of continued fraction convergents to sqrt(314). -/
theorem A041593.anchor (n : ℕ) :
    (A041593 n : ℝ) = (GenContFract.of (√314 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 314 17 [17, 8, 12, 5, 12, 8, 17] [25, 10, 17, 17, 10, 25, 1] = true := by decide +kernel
  rw [show (√314 : ℝ) = √((314 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 17) (Ps := [17, 8, 12, 5, 12, 8, 17]) (Qs := [25, 10, 17, 17, 10, 25, 1]) (f := A041593) (u0 := 0) (u1 := 1)
    (s := 1) (K := 14) (L := 7) (L2 := 14) (t := 886) (d := -1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041593, A041593.P10494356657372404152.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A041593, A041593.P10494356657372404152.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
