import Prog.A042.A0420
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A042092: Numerators of continued fraction convergents to sqrt(570). -/
theorem A042092.anchor (n : ℕ) :
    (A042092 n : ℝ) = (GenContFract.of (√570 : ℝ)).nums n := by
  have hv : SequenceProof.SqrtCF.valid 570 23 [23, 18, 18, 23] [41, 6, 41, 1] = true := by decide +kernel
  rw [show (√570 : ℝ) = √((570 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.nums_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 23) (Ps := [23, 18, 18, 23]) (Qs := [41, 6, 41, 1]) (f := A042092) (u0 := 1) (u1 := 23)
    (s := 1) (K := 8) (L := 4) (L2 := 8) (t := 382) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A042092, A042092.P15082508590627992524.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A042092, A042092.P15082508590627992524.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
