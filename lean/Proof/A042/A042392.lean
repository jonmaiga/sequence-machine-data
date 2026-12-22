import Prog.A042.A0423
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A042392: Numerators of continued fraction convergents to sqrt(723). -/
theorem A042392.anchor (n : ℕ) :
    (A042392 n : ℝ) = (GenContFract.of (√723 : ℝ)).nums n := by
  have hv : SequenceProof.SqrtCF.valid 723 26 [26, 21, 21, 26] [47, 6, 47, 1] = true := by decide +kernel
  rw [show (√723 : ℝ) = √((723 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.nums_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 26) (Ps := [26, 21, 21, 26]) (Qs := [47, 6, 47, 1]) (f := A042392) (u0 := 1) (u1 := 26)
    (s := 1) (K := 8) (L := 4) (L2 := 8) (t := 484) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A042392, A042392.P12076691381768011679.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A042392, A042392.P12076691381768011679.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
