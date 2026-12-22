import Prog.A042.A0423
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A042324: Numerators of continued fraction convergents to sqrt(689). -/
theorem A042324.anchor (n : ℕ) :
    (A042324 n : ℝ) = (GenContFract.of (√689 : ℝ)).nums n := by
  have hv : SequenceProof.SqrtCF.valid 689 26 [26, 26] [13, 1] = true := by decide +kernel
  rw [show (√689 : ℝ) = √((689 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.nums_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 26) (Ps := [26, 26]) (Qs := [13, 1]) (f := A042324) (u0 := 1) (u1 := 26)
    (s := 1) (K := 4) (L := 2) (L2 := 4) (t := 210) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A042324, A042324.P9736345496201248723.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A042324, A042324.P9736345496201248723.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
