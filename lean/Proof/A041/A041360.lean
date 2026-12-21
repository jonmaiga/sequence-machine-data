import Prog.A041.A0413
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A041360: Numerators of continued fraction convergents to sqrt(194). -/
theorem A041360.anchor (n : ℕ) :
    (A041360 n : ℝ) = (GenContFract.of (√194 : ℝ)).nums n := by
  have hv : SequenceProof.SqrtCF.valid 194 13 [13, 12, 12, 13] [25, 2, 25, 1] = true := by decide +kernel
  rw [show (√194 : ℝ) = √((194 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.nums_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 13) (Ps := [13, 12, 12, 13]) (Qs := [25, 2, 25, 1]) (f := A041360) (u0 := 1) (u1 := 13)
    (s := 1) (K := 8) (L := 4) (L2 := 8) (t := 390) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041360, A041360.P10952552329446114464.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A041360, A041360.P10952552329446114464.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
