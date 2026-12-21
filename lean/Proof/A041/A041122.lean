import Prog.A041.A0411
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A041122: Numerators of continued fraction convergents to sqrt(70). -/
theorem A041122.anchor (n : ℕ) :
    (A041122 n : ℝ) = (GenContFract.of (√70 : ℝ)).nums n := by
  have hv : SequenceProof.SqrtCF.valid 70 8 [8, 4, 5, 5, 4, 8] [6, 9, 5, 9, 6, 1] = true := by decide +kernel
  rw [show (√70 : ℝ) = √((70 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.nums_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 8) (Ps := [8, 4, 5, 5, 4, 8]) (Qs := [6, 9, 5, 9, 6, 1]) (f := A041122) (u0 := 1) (u1 := 8)
    (s := 1) (K := 12) (L := 6) (L2 := 12) (t := 502) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041122, A041122.P1721460581939703360.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A041122, A041122.P1721460581939703360.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
