import Prog.A042.A0420
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A042089: Denominators of continued fraction convergents to sqrt(568). -/
theorem A042089.anchor (n : ℕ) :
    (A042089 n : ℝ) = (GenContFract.of (√568 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 568 23 [23, 16, 16, 23] [39, 8, 39, 1] = true := by decide +kernel
  rw [show (√568 : ℝ) = √((568 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 23) (Ps := [23, 16, 16, 23]) (Qs := [39, 8, 39, 1]) (f := A042089) (u0 := 0) (u1 := 1)
    (s := 1) (K := 8) (L := 4) (L2 := 8) (t := 286) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A042089, A042089.P10083048613067083888.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A042089, A042089.P10083048613067083888.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
