import Prog.A041.A0416
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A041663: Denominators of continued fraction convergents to sqrt(350). -/
theorem A041663.anchor (n : ℕ) :
    (A041663 n : ℝ) = (GenContFract.of (√350 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 350 18 [18, 8, 14, 14, 8, 18] [26, 11, 14, 11, 26, 1] = true := by decide +kernel
  rw [show (√350 : ℝ) = √((350 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 18) (Ps := [18, 8, 14, 14, 8, 18]) (Qs := [26, 11, 14, 11, 26, 1]) (f := A041663) (u0 := 0) (u1 := 1)
    (s := 1) (K := 12) (L := 6) (L2 := 12) (t := 898) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041663, A041663.P8873050077080342138.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A041663, A041663.P8873050077080342138.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
