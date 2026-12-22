import Prog.A041.A0418
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A041834: Numerators of continued fraction convergents to sqrt(438). -/
theorem A041834.anchor (n : ℕ) :
    (A041834 n : ℝ) = (GenContFract.of (√438 : ℝ)).nums n := by
  have hv : SequenceProof.SqrtCF.valid 438 20 [20, 18, 18, 20] [38, 3, 38, 1] = true := by decide +kernel
  rw [show (√438 : ℝ) = √((438 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.nums_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 20) (Ps := [20, 18, 18, 20]) (Qs := [38, 3, 38, 1]) (f := A041834) (u0 := 1) (u1 := 20)
    (s := 1) (K := 8) (L := 4) (L2 := 8) (t := 586) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041834, A041834.P13355718361032650180.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A041834, A041834.P13355718361032650180.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
