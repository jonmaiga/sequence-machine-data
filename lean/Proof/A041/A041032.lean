import Prog.A041.A0410
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A041032: Numerators of continued fraction convergents to sqrt(21). -/
theorem A041032.anchor (n : ℕ) :
    (A041032 n : ℝ) = (GenContFract.of (√21 : ℝ)).nums n := by
  have hv : SequenceProof.SqrtCF.valid 21 4 [4, 1, 3, 3, 1, 4] [5, 4, 3, 4, 5, 1] = true := by decide +kernel
  rw [show (√21 : ℝ) = √((21 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.nums_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 4) (Ps := [4, 1, 3, 3, 1, 4]) (Qs := [5, 4, 3, 4, 5, 1]) (f := A041032) (u0 := 1) (u1 := 4)
    (s := 1) (K := 12) (L := 6) (L2 := 12) (t := 110) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041032, A041032.P13470660722731528506.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A041032, A041032.P13470660722731528506.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
