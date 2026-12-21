import Prog.A042.A0427
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A042720: Numerators of continued fraction convergents to sqrt(890). -/
theorem A042720.anchor (n : ℕ) :
    (A042720 n : ℝ) = (GenContFract.of (√890 : ℝ)).nums n := by
  have hv : SequenceProof.SqrtCF.valid 890 29 [29, 20, 20, 29] [49, 10, 49, 1] = true := by decide +kernel
  rw [show (√890 : ℝ) = √((890 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.nums_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 29) (Ps := [29, 20, 20, 29]) (Qs := [49, 10, 49, 1]) (f := A042720) (u0 := 1) (u1 := 29)
    (s := 1) (K := 8) (L := 4) (L2 := 8) (t := 358) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A042720, A042720.P11509828905076518481.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A042720, A042720.P11509828905076518481.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
