import Prog.A041.A0415
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A041504: Numerators of continued fraction convergents to sqrt(269). -/
theorem A041504.anchor (n : ℕ) :
    (A041504 n : ℝ) = (GenContFract.of (√269 : ℝ)).nums n := by
  have hv : SequenceProof.SqrtCF.valid 269 16 [16, 10, 16] [13, 13, 1] = true := by decide +kernel
  rw [show (√269 : ℝ) = √((269 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.nums_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 16) (Ps := [16, 10, 16]) (Qs := [13, 13, 1]) (f := A041504) (u0 := 1) (u1 := 16)
    (s := 1) (K := 6) (L := 3) (L2 := 6) (t := 164) (d := -1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041504, A041504.P17117789972309414542.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A041504, A041504.P17117789972309414542.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
