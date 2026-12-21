import Prog.A042.A0428
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A042860: Numerators of continued fraction convergents to sqrt(962). -/
theorem A042860.anchor (n : ℕ) :
    (A042860 n : ℝ) = (GenContFract.of (√962 : ℝ)).nums n := by
  have hv : SequenceProof.SqrtCF.valid 962 31 [31] [1] = true := by decide +kernel
  rw [show (√962 : ℝ) = √((962 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.nums_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 31) (Ps := [31]) (Qs := [1]) (f := A042860) (u0 := 1) (u1 := 31)
    (s := 1) (K := 2) (L := 1) (L2 := 2) (t := 62) (d := -1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A042860, A042860.P11787416017301334771.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A042860, A042860.P11787416017301334771.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
