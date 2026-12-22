import Prog.A042.A0422
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A042298: Numerators of continued fraction convergents to sqrt(675). -/
theorem A042298.anchor (n : ℕ) :
    (A042298 n : ℝ) = (GenContFract.of (√675 : ℝ)).nums n := by
  have hv : SequenceProof.SqrtCF.valid 675 25 [25, 25] [50, 1] = true := by decide +kernel
  rw [show (√675 : ℝ) = √((675 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.nums_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 25) (Ps := [25, 25]) (Qs := [50, 1]) (f := A042298) (u0 := 1) (u1 := 25)
    (s := 1) (K := 4) (L := 2) (L2 := 4) (t := 52) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A042298, A042298.P6560677371426732849.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A042298, A042298.P6560677371426732849.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
