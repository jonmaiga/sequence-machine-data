import Prog.A041.A0419
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A041974: Numerators of continued fraction convergents to sqrt(510). -/
theorem A041974.anchor (n : ℕ) :
    (A041974 n : ℝ) = (GenContFract.of (√510 : ℝ)).nums n := by
  have hv : SequenceProof.SqrtCF.valid 510 22 [22, 4, 15, 15, 4, 22] [26, 19, 15, 19, 26, 1] = true := by decide +kernel
  rw [show (√510 : ℝ) = √((510 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.nums_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 22) (Ps := [22, 4, 15, 15, 4, 22]) (Qs := [26, 19, 15, 19, 26, 1]) (f := A041974) (u0 := 1) (u1 := 22)
    (s := 1) (K := 12) (L := 6) (L2 := 12) (t := 542) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041974, A041974.P17763189816290408034.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A041974, A041974.P17763189816290408034.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
