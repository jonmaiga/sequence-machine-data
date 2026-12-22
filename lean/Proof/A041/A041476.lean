import Prog.A041.A0414
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A041476: Numerators of continued fraction convergents to sqrt(254). -/
theorem A041476.anchor (n : ℕ) :
    (A041476 n : ℝ) = (GenContFract.of (√254 : ℝ)).nums n := by
  have hv : SequenceProof.SqrtCF.valid 254 15 [15, 14, 14, 15] [29, 2, 29, 1] = true := by decide +kernel
  rw [show (√254 : ℝ) = √((254 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.nums_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 15) (Ps := [15, 14, 14, 15]) (Qs := [29, 2, 29, 1]) (f := A041476) (u0 := 1) (u1 := 15)
    (s := 1) (K := 8) (L := 4) (L2 := 8) (t := 510) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041476, A041476.P6733921093853630762.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A041476, A041476.P6733921093853630762.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
