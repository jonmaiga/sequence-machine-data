import Prog.A041.A0411
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A041182: Numerators of continued fraction convergents to sqrt(102). -/
theorem A041182.anchor (n : ℕ) :
    (A041182 n : ℝ) = (GenContFract.of (√102 : ℝ)).nums n := by
  have hv : SequenceProof.SqrtCF.valid 102 10 [10, 10] [2, 1] = true := by decide +kernel
  rw [show (√102 : ℝ) = √((102 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.nums_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 10) (Ps := [10, 10]) (Qs := [2, 1]) (f := A041182) (u0 := 1) (u1 := 10)
    (s := 1) (K := 4) (L := 2) (L2 := 4) (t := 202) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041182, A041182.P250017891824697020.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A041182, A041182.P250017891824697020.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
