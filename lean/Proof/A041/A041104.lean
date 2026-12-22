import Prog.A041.A0411
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A041104: Numerators of continued fraction convergents to sqrt(60). -/
theorem A041104.anchor (n : ℕ) :
    (A041104 n : ℝ) = (GenContFract.of (√60 : ℝ)).nums n := by
  have hv : SequenceProof.SqrtCF.valid 60 7 [7, 4, 4, 7] [11, 4, 11, 1] = true := by decide +kernel
  rw [show (√60 : ℝ) = √((60 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.nums_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 7) (Ps := [7, 4, 4, 7]) (Qs := [11, 4, 11, 1]) (f := A041104) (u0 := 1) (u1 := 7)
    (s := 1) (K := 8) (L := 4) (L2 := 8) (t := 62) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041104, A041104.P9221153074372748139.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A041104, A041104.P9221153074372748139.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
