import Prog.A041.A0414
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A041406: Numerators of continued fraction convergents to sqrt(218). -/
theorem A041406.anchor (n : ℕ) :
    (A041406 n : ℝ) = (GenContFract.of (√218 : ℝ)).nums n := by
  have hv : SequenceProof.SqrtCF.valid 218 14 [14, 8, 13, 8, 14] [22, 7, 7, 22, 1] = true := by decide +kernel
  rw [show (√218 : ℝ) = √((218 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.nums_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 14) (Ps := [14, 8, 13, 8, 14]) (Qs := [22, 7, 7, 22, 1]) (f := A041406) (u0 := 1) (u1 := 14)
    (s := 1) (K := 10) (L := 5) (L2 := 10) (t := 502) (d := -1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041406, A041406.P12398268802512410184.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A041406, A041406.P12398268802512410184.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
