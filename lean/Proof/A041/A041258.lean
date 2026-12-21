import Prog.A041.A0412
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A041258: Numerators of continued fraction convergents to sqrt(141). -/
theorem A041258.anchor (n : ℕ) :
    (A041258 n : ℝ) = (GenContFract.of (√141 : ℝ)).nums n := by
  have hv : SequenceProof.SqrtCF.valid 141 11 [11, 9, 9, 11] [20, 3, 20, 1] = true := by decide +kernel
  rw [show (√141 : ℝ) = √((141 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.nums_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 11) (Ps := [11, 9, 9, 11]) (Qs := [20, 3, 20, 1]) (f := A041258) (u0 := 1) (u1 := 11)
    (s := 1) (K := 8) (L := 4) (L2 := 8) (t := 190) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041258, A041258.P8746754455525830077.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A041258, A041258.P8746754455525830077.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
