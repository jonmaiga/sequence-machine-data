import Prog.A041.A0410
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A041090: Numerators of continued fraction convergents to sqrt(53). -/
theorem A041090.anchor (n : ℕ) :
    (A041090 n : ℝ) = (GenContFract.of (√53 : ℝ)).nums n := by
  have hv : SequenceProof.SqrtCF.valid 53 7 [7, 5, 2, 5, 7] [4, 7, 7, 4, 1] = true := by decide +kernel
  rw [show (√53 : ℝ) = √((53 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.nums_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 7) (Ps := [7, 5, 2, 5, 7]) (Qs := [4, 7, 7, 4, 1]) (f := A041090) (u0 := 1) (u1 := 7)
    (s := 1) (K := 10) (L := 5) (L2 := 10) (t := 364) (d := -1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041090, A041090.P18073615877324927733.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A041090, A041090.P18073615877324927733.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
