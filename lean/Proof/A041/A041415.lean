import Prog.A041.A0414
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A041415: Denominators of continued fraction convergents to sqrt(222). -/
theorem A041415.anchor (n : ℕ) :
    (A041415 n : ℝ) = (GenContFract.of (√222 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 222 14 [14, 12, 12, 14] [26, 3, 26, 1] = true := by decide +kernel
  rw [show (√222 : ℝ) = √((222 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 14) (Ps := [14, 12, 12, 14]) (Qs := [26, 3, 26, 1]) (f := A041415) (u0 := 0) (u1 := 1)
    (s := 1) (K := 8) (L := 4) (L2 := 8) (t := 298) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041415, A041415.P16366715974581146606.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A041415, A041415.P16366715974581146606.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
