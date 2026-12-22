import Prog.A041.A0415
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A041516: Numerators of continued fraction convergents to sqrt(275). -/
theorem A041516.anchor (n : ℕ) :
    (A041516 n : ℝ) = (GenContFract.of (√275 : ℝ)).nums n := by
  have hv : SequenceProof.SqrtCF.valid 275 16 [16, 3, 11, 11, 3, 16] [19, 14, 11, 14, 19, 1] = true := by decide +kernel
  rw [show (√275 : ℝ) = √((275 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.nums_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 16) (Ps := [16, 3, 11, 11, 3, 16]) (Qs := [19, 14, 11, 14, 19, 1]) (f := A041516) (u0 := 1) (u1 := 16)
    (s := 1) (K := 12) (L := 6) (L2 := 12) (t := 398) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041516, A041516.P13235723902728570632.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A041516, A041516.P13235723902728570632.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
