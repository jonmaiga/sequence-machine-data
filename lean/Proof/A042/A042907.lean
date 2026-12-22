import Prog.A042.A0429
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A042907: Denominators of continued fraction convergents to sqrt(985). -/
theorem A042907.anchor (n : ℕ) :
    (A042907 n : ℝ) = (GenContFract.of (√985 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 985 31 [31, 17, 12, 17, 31] [24, 29, 29, 24, 1] = true := by decide +kernel
  rw [show (√985 : ℝ) = √((985 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 31) (Ps := [31, 17, 12, 17, 31]) (Qs := [24, 29, 29, 24, 1]) (f := A042907) (u0 := 0) (u1 := 1)
    (s := 1) (K := 10) (L := 5) (L2 := 10) (t := 816) (d := -1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A042907, A042907.P16005379860829955719.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A042907, A042907.P16005379860829955719.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
