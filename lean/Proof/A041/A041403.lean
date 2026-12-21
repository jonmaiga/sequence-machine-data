import Prog.A041.A0414
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A041403: Denominators of continued fraction convergents to sqrt(216). -/
theorem A041403.anchor (n : ℕ) :
    (A041403 n : ℝ) = (GenContFract.of (√216 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 216 14 [14, 6, 12, 12, 6, 14] [20, 9, 8, 9, 20, 1] = true := by decide +kernel
  rw [show (√216 : ℝ) = √((216 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 14) (Ps := [14, 6, 12, 12, 6, 14]) (Qs := [20, 9, 8, 9, 20, 1]) (f := A041403) (u0 := 0) (u1 := 1)
    (s := 1) (K := 12) (L := 6) (L2 := 12) (t := 970) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041403, A041403.P11385881168454119545.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A041403, A041403.P11385881168454119545.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
