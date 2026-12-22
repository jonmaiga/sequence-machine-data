import Prog.A041.A0413
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A041339: Denominators of continued fraction convergents to sqrt(183). -/
theorem A041339.anchor (n : ℕ) :
    (A041339 n : ℝ) = (GenContFract.of (√183 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 183 13 [13, 1, 12, 12, 1, 13] [14, 13, 3, 13, 14, 1] = true := by decide +kernel
  rw [show (√183 : ℝ) = √((183 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 13) (Ps := [13, 1, 12, 12, 1, 13]) (Qs := [14, 13, 3, 13, 14, 1]) (f := A041339) (u0 := 0) (u1 := 1)
    (s := 1) (K := 12) (L := 6) (L2 := 12) (t := 974) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041339, A041339.P3923021033332159273.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A041339, A041339.P3923021033332159273.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
