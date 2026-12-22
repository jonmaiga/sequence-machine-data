import Prog.A041.A0415
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A041580: Numerators of continued fraction convergents to sqrt(308). -/
theorem A041580.anchor (n : ℕ) :
    (A041580 n : ℝ) = (GenContFract.of (√308 : ℝ)).nums n := by
  have hv : SequenceProof.SqrtCF.valid 308 17 [17, 2, 14, 14, 2, 17] [19, 16, 7, 16, 19, 1] = true := by decide +kernel
  rw [show (√308 : ℝ) = √((308 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.nums_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 17) (Ps := [17, 2, 14, 14, 2, 17]) (Qs := [19, 16, 7, 16, 19, 1]) (f := A041580) (u0 := 1) (u1 := 17)
    (s := 1) (K := 12) (L := 6) (L2 := 12) (t := 702) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041580, A041580.P2007781096684343928.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A041580, A041580.P2007781096684343928.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
