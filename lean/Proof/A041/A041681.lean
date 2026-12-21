import Prog.A041.A0416
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A041681: Denominators of continued fraction convergents to sqrt(359). -/
theorem A041681.anchor (n : ℕ) :
    (A041681 n : ℝ) = (GenContFract.of (√359 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 359 18 [18, 17, 17, 18] [35, 2, 35, 1] = true := by decide +kernel
  rw [show (√359 : ℝ) = √((359 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 18) (Ps := [18, 17, 17, 18]) (Qs := [35, 2, 35, 1]) (f := A041681) (u0 := 0) (u1 := 1)
    (s := 1) (K := 8) (L := 4) (L2 := 8) (t := 720) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041681, A041681.P9889885328168235789.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A041681, A041681.P9889885328168235789.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
