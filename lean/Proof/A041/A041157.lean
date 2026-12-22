import Prog.A041.A0411
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A041157: Denominators of continued fraction convergents to sqrt(88). -/
theorem A041157.anchor (n : ℕ) :
    (A041157 n : ℝ) = (GenContFract.of (√88 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 88 9 [9, 5, 4, 4, 5, 9] [7, 9, 8, 9, 7, 1] = true := by decide +kernel
  rw [show (√88 : ℝ) = √((88 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 9) (Ps := [9, 5, 4, 4, 5, 9]) (Qs := [7, 9, 8, 9, 7, 1]) (f := A041157) (u0 := 0) (u1 := 1)
    (s := 1) (K := 12) (L := 6) (L2 := 12) (t := 394) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041157, A041157.P12457417426243982632.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A041157, A041157.P12457417426243982632.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
