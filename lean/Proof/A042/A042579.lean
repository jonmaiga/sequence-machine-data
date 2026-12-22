import Prog.A042.A0425
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A042579: Denominators of continued fraction convergents to sqrt(818). -/
theorem A042579.anchor (n : ℕ) :
    (A042579 n : ℝ) = (GenContFract.of (√818 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 818 28 [28, 6, 17, 6, 28] [34, 23, 23, 34, 1] = true := by decide +kernel
  rw [show (√818 : ℝ) = √((818 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 28) (Ps := [28, 6, 17, 6, 28]) (Qs := [34, 23, 23, 34, 1]) (f := A042579) (u0 := 0) (u1 := 1)
    (s := 1) (K := 10) (L := 5) (L2 := 10) (t := 286) (d := -1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A042579, A042579.P12787029388015802348.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A042579, A042579.P12787029388015802348.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
