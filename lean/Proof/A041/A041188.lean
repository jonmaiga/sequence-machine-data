import Prog.A041.A0411
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A041188: Numerators of continued fraction convergents to sqrt(105). -/
theorem A041188.anchor (n : ℕ) :
    (A041188 n : ℝ) = (GenContFract.of (√105 : ℝ)).nums n := by
  have hv : SequenceProof.SqrtCF.valid 105 10 [10, 10] [5, 1] = true := by decide +kernel
  rw [show (√105 : ℝ) = √((105 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.nums_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 10) (Ps := [10, 10]) (Qs := [5, 1]) (f := A041188) (u0 := 1) (u1 := 10)
    (s := 1) (K := 4) (L := 2) (L2 := 4) (t := 82) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041188, A041188.P10514664142406107702.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A041188, A041188.P10514664142406107702.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
