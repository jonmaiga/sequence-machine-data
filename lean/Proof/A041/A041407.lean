import Prog.A041.A0414
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A041407: Denominators of continued fraction convergents to sqrt(218). -/
theorem A041407.anchor (n : ℕ) :
    (A041407 n : ℝ) = (GenContFract.of (√218 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 218 14 [14, 8, 13, 8, 14] [22, 7, 7, 22, 1] = true := by decide +kernel
  rw [show (√218 : ℝ) = √((218 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 14) (Ps := [14, 8, 13, 8, 14]) (Qs := [22, 7, 7, 22, 1]) (f := A041407) (u0 := 0) (u1 := 1)
    (s := 1) (K := 10) (L := 5) (L2 := 10) (t := 502) (d := -1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041407, A041407.P7141491336391729684.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A041407, A041407.P7141491336391729684.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
