import Prog.A041.A0411
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A041159: Denominators of continued fraction convergents to sqrt(89). -/
theorem A041159.anchor (n : ℕ) :
    (A041159 n : ℝ) = (GenContFract.of (√89 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 89 9 [9, 7, 8, 7, 9] [8, 5, 5, 8, 1] = true := by decide +kernel
  rw [show (√89 : ℝ) = √((89 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 9) (Ps := [9, 7, 8, 7, 9]) (Qs := [8, 5, 5, 8, 1]) (f := A041159) (u0 := 0) (u1 := 1)
    (s := 1) (K := 10) (L := 5) (L2 := 10) (t := 1000) (d := -1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041159, A041159.P16037558502269870204.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A041159, A041159.P16037558502269870204.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
