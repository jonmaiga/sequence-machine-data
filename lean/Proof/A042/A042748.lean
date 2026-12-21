import Prog.A042.A0427
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A042748: Numerators of continued fraction convergents to sqrt(905). -/
theorem A042748.anchor (n : ℕ) :
    (A042748 n : ℝ) = (GenContFract.of (√905 : ℝ)).nums n := by
  have hv : SequenceProof.SqrtCF.valid 905 30 [30, 30] [5, 1] = true := by decide +kernel
  rw [show (√905 : ℝ) = √((905 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.nums_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 30) (Ps := [30, 30]) (Qs := [5, 1]) (f := A042748) (u0 := 1) (u1 := 30)
    (s := 1) (K := 4) (L := 2) (L2 := 4) (t := 722) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A042748, A042748.P2272936892944379568.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A042748, A042748.P2272936892944379568.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
