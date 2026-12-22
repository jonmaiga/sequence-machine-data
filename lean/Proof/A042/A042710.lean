import Prog.A042.A0427
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A042710: Numerators of continued fraction convergents to sqrt(885). -/
theorem A042710.anchor (n : ℕ) :
    (A042710 n : ℝ) = (GenContFract.of (√885 : ℝ)).nums n := by
  have hv : SequenceProof.SqrtCF.valid 885 29 [29, 15, 15, 29] [44, 15, 44, 1] = true := by decide +kernel
  rw [show (√885 : ℝ) = √((885 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.nums_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 29) (Ps := [29, 15, 15, 29]) (Qs := [44, 15, 44, 1]) (f := A042710) (u0 := 1) (u1 := 29)
    (s := 1) (K := 8) (L := 4) (L2 := 8) (t := 238) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A042710, A042710.P14675622694299700257.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A042710, A042710.P14675622694299700257.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
