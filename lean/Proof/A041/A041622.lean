import Prog.A041.A0416
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A041622: Numerators of continued fraction convergents to sqrt(330). -/
theorem A041622.anchor (n : ℕ) :
    (A041622 n : ℝ) = (GenContFract.of (√330 : ℝ)).nums n := by
  have hv : SequenceProof.SqrtCF.valid 330 18 [18, 18] [6, 1] = true := by decide +kernel
  rw [show (√330 : ℝ) = √((330 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.nums_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 18) (Ps := [18, 18]) (Qs := [6, 1]) (f := A041622) (u0 := 1) (u1 := 18)
    (s := 1) (K := 4) (L := 2) (L2 := 4) (t := 218) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041622, A041622.P1917759964948307331.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A041622, A041622.P1917759964948307331.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
