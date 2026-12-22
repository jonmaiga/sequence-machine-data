import Prog.A041.A0411
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A041150: Numerators of continued fraction convergents to sqrt(85). -/
theorem A041150.anchor (n : ℕ) :
    (A041150 n : ℝ) = (GenContFract.of (√85 : ℝ)).nums n := by
  have hv : SequenceProof.SqrtCF.valid 85 9 [9, 7, 2, 7, 9] [4, 9, 9, 4, 1] = true := by decide +kernel
  rw [show (√85 : ℝ) = √((85 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.nums_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 9) (Ps := [9, 7, 2, 7, 9]) (Qs := [4, 9, 9, 4, 1]) (f := A041150) (u0 := 1) (u1 := 9)
    (s := 1) (K := 10) (L := 5) (L2 := 10) (t := 756) (d := -1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041150, A041150.P17873351662861142641.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A041150, A041150.P17873351662861142641.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
