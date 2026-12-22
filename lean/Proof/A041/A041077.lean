import Prog.A041.A0410
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A041077: Denominators of continued fraction convergents to sqrt(45). -/
theorem A041077.anchor (n : ℕ) :
    (A041077 n : ℝ) = (GenContFract.of (√45 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 45 6 [6, 3, 5, 5, 3, 6] [9, 4, 5, 4, 9, 1] = true := by decide +kernel
  rw [show (√45 : ℝ) = √((45 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 6) (Ps := [6, 3, 5, 5, 3, 6]) (Qs := [9, 4, 5, 4, 9, 1]) (f := A041077) (u0 := 0) (u1 := 1)
    (s := 1) (K := 12) (L := 6) (L2 := 12) (t := 322) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041077, A041077.P14418501201599935631.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A041077, A041077.P14418501201599935631.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
