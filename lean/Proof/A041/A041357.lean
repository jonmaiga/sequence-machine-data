import Prog.A041.A0413
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A041357: Denominators of continued fraction convergents to sqrt(192). -/
theorem A041357.anchor (n : ℕ) :
    (A041357 n : ℝ) = (GenContFract.of (√192 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 192 13 [13, 10, 10, 13] [23, 4, 23, 1] = true := by decide +kernel
  rw [show (√192 : ℝ) = √((192 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 13) (Ps := [13, 10, 10, 13]) (Qs := [23, 4, 23, 1]) (f := A041357) (u0 := 0) (u1 := 1)
    (s := 1) (K := 8) (L := 4) (L2 := 8) (t := 194) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041357, A041357.P3386520607525233712.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A041357, A041357.P3386520607525233712.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
