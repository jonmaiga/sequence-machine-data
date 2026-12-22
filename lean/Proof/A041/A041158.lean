import Prog.A041.A0411
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A041158: Numerators of continued fraction convergents to sqrt(89). -/
theorem A041158.anchor (n : ℕ) :
    (A041158 n : ℝ) = (GenContFract.of (√89 : ℝ)).nums n := by
  have hv : SequenceProof.SqrtCF.valid 89 9 [9, 7, 8, 7, 9] [8, 5, 5, 8, 1] = true := by decide +kernel
  rw [show (√89 : ℝ) = √((89 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.nums_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 9) (Ps := [9, 7, 8, 7, 9]) (Qs := [8, 5, 5, 8, 1]) (f := A041158) (u0 := 1) (u1 := 9)
    (s := 1) (K := 10) (L := 5) (L2 := 10) (t := 1000) (d := -1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041158, A041158.P4897658709184812036.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A041158, A041158.P4897658709184812036.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
