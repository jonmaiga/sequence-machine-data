import Prog.A042.A0423
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A042300: Numerators of continued fraction convergents to sqrt(677). -/
theorem A042300.anchor (n : ℕ) :
    (A042300 n : ℝ) = (GenContFract.of (√677 : ℝ)).nums n := by
  have hv : SequenceProof.SqrtCF.valid 677 26 [26] [1] = true := by decide +kernel
  rw [show (√677 : ℝ) = √((677 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.nums_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 26) (Ps := [26]) (Qs := [1]) (f := A042300) (u0 := 1) (u1 := 26)
    (s := 1) (K := 2) (L := 1) (L2 := 2) (t := 52) (d := -1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A042300, A042300.P173315665210422375.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A042300, A042300.P173315665210422375.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
