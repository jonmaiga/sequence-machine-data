import Prog.A042.A0422
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A042274: Numerators of continued fraction convergents to sqrt(663). -/
theorem A042274.anchor (n : ℕ) :
    (A042274 n : ℝ) = (GenContFract.of (√663 : ℝ)).nums n := by
  have hv : SequenceProof.SqrtCF.valid 663 25 [25, 13, 13, 25] [38, 13, 38, 1] = true := by decide +kernel
  rw [show (√663 : ℝ) = √((663 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.nums_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 25) (Ps := [25, 13, 13, 25]) (Qs := [38, 13, 38, 1]) (f := A042274) (u0 := 1) (u1 := 25)
    (s := 1) (K := 8) (L := 4) (L2 := 8) (t := 206) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A042274, A042274.P11902962462473746711.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A042274, A042274.P11902962462473746711.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
