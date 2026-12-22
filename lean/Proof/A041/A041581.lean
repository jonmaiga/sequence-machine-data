import Prog.A041.A0415
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A041581: Denominators of continued fraction convergents to sqrt(308). -/
theorem A041581.anchor (n : ℕ) :
    (A041581 n : ℝ) = (GenContFract.of (√308 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 308 17 [17, 2, 14, 14, 2, 17] [19, 16, 7, 16, 19, 1] = true := by decide +kernel
  rw [show (√308 : ℝ) = √((308 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 17) (Ps := [17, 2, 14, 14, 2, 17]) (Qs := [19, 16, 7, 16, 19, 1]) (f := A041581) (u0 := 0) (u1 := 1)
    (s := 1) (K := 12) (L := 6) (L2 := 12) (t := 702) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041581, A041581.P8700521349599848660.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A041581, A041581.P8700521349599848660.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
