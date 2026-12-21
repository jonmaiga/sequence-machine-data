import Prog.A041.A0413
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A041332: Numerators of continued fraction convergents to sqrt(180). -/
theorem A041332.anchor (n : ℕ) :
    (A041332 n : ℝ) = (GenContFract.of (√180 : ℝ)).nums n := by
  have hv : SequenceProof.SqrtCF.valid 180 13 [13, 9, 9, 13] [11, 9, 11, 1] = true := by decide +kernel
  rw [show (√180 : ℝ) = √((180 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.nums_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 13) (Ps := [13, 9, 9, 13]) (Qs := [11, 9, 11, 1]) (f := A041332) (u0 := 1) (u1 := 13)
    (s := 1) (K := 8) (L := 4) (L2 := 8) (t := 322) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041332, A041332.P8305530343199949759.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A041332, A041332.P8305530343199949759.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
