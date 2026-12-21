import Prog.A041.A0412
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A041252: Numerators of continued fraction convergents to sqrt(138). -/
theorem A041252.anchor (n : ℕ) :
    (A041252 n : ℝ) = (GenContFract.of (√138 : ℝ)).nums n := by
  have hv : SequenceProof.SqrtCF.valid 138 11 [11, 6, 6, 11] [17, 6, 17, 1] = true := by decide +kernel
  rw [show (√138 : ℝ) = √((138 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.nums_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 11) (Ps := [11, 6, 6, 11]) (Qs := [17, 6, 17, 1]) (f := A041252) (u0 := 1) (u1 := 11)
    (s := 1) (K := 8) (L := 4) (L2 := 8) (t := 94) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041252, A041252.P7205048217987027397.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A041252, A041252.P7205048217987027397.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
