import Prog.A042.A0420
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A042080: Numerators of continued fraction convergents to sqrt(564). -/
theorem A042080.anchor (n : ℕ) :
    (A042080 n : ℝ) = (GenContFract.of (√564 : ℝ)).nums n := by
  have hv : SequenceProof.SqrtCF.valid 564 23 [23, 12, 12, 23] [35, 12, 35, 1] = true := by decide +kernel
  rw [show (√564 : ℝ) = √((564 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.nums_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 23) (Ps := [23, 12, 12, 23]) (Qs := [35, 12, 35, 1]) (f := A042080) (u0 := 1) (u1 := 23)
    (s := 1) (K := 8) (L := 4) (L2 := 8) (t := 190) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A042080, A042080.P12005670131169251001.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A042080, A042080.P12005670131169251001.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
