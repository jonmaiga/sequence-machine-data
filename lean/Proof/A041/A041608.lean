import Prog.A041.A0416
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A041608: Numerators of continued fraction convergents to sqrt(322). -/
theorem A041608.anchor (n : ℕ) :
    (A041608 n : ℝ) = (GenContFract.of (√322 : ℝ)).nums n := by
  have hv : SequenceProof.SqrtCF.valid 322 17 [17, 16, 16, 17] [33, 2, 33, 1] = true := by decide +kernel
  rw [show (√322 : ℝ) = √((322 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.nums_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 17) (Ps := [17, 16, 16, 17]) (Qs := [33, 2, 33, 1]) (f := A041608) (u0 := 1) (u1 := 17)
    (s := 1) (K := 8) (L := 4) (L2 := 8) (t := 646) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041608, A041608.P6571989644758806238.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A041608, A041608.P6571989644758806238.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
