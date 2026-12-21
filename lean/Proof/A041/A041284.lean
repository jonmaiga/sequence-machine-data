import Prog.A041.A0412
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A041284: Numerators of continued fraction convergents to sqrt(155). -/
theorem A041284.anchor (n : ℕ) :
    (A041284 n : ℝ) = (GenContFract.of (√155 : ℝ)).nums n := by
  have hv : SequenceProof.SqrtCF.valid 155 12 [12, 10, 10, 12] [11, 5, 11, 1] = true := by decide +kernel
  rw [show (√155 : ℝ) = √((155 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.nums_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 12) (Ps := [12, 10, 10, 12]) (Qs := [11, 5, 11, 1]) (f := A041284) (u0 := 1) (u1 := 12)
    (s := 1) (K := 8) (L := 4) (L2 := 8) (t := 498) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041284, A041284.P11834699375036022689.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A041284, A041284.P11834699375036022689.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
