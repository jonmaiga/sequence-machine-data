import Prog.A041.A0412
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A041236: Numerators of continued fraction convergents to sqrt(130). -/
theorem A041236.anchor (n : ℕ) :
    (A041236 n : ℝ) = (GenContFract.of (√130 : ℝ)).nums n := by
  have hv : SequenceProof.SqrtCF.valid 130 11 [11, 7, 11] [9, 9, 1] = true := by decide +kernel
  rw [show (√130 : ℝ) = √((130 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.nums_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 11) (Ps := [11, 7, 11]) (Qs := [9, 9, 1]) (f := A041236) (u0 := 1) (u1 := 11)
    (s := 1) (K := 6) (L := 3) (L2 := 6) (t := 114) (d := -1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041236, A041236.P5548560776449265928.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A041236, A041236.P5548560776449265928.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
