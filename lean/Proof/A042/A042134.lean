import Prog.A042.A0421
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A042134: Numerators of continued fraction convergents to sqrt(592). -/
theorem A042134.anchor (n : ℕ) :
    (A042134 n : ℝ) = (GenContFract.of (√592 : ℝ)).nums n := by
  have hv : SequenceProof.SqrtCF.valid 592 24 [24, 24] [16, 1] = true := by decide +kernel
  rw [show (√592 : ℝ) = √((592 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.nums_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 24) (Ps := [24, 24]) (Qs := [16, 1]) (f := A042134) (u0 := 1) (u1 := 24)
    (s := 1) (K := 4) (L := 2) (L2 := 4) (t := 146) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A042134, A042134.P847948777312786986.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A042134, A042134.P847948777312786986.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
