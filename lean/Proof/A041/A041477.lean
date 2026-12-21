import Prog.A041.A0414
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A041477: Denominators of continued fraction convergents to sqrt(254). -/
theorem A041477.anchor (n : ℕ) :
    (A041477 n : ℝ) = (GenContFract.of (√254 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 254 15 [15, 14, 14, 15] [29, 2, 29, 1] = true := by decide +kernel
  rw [show (√254 : ℝ) = √((254 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 15) (Ps := [15, 14, 14, 15]) (Qs := [29, 2, 29, 1]) (f := A041477) (u0 := 0) (u1 := 1)
    (s := 1) (K := 8) (L := 4) (L2 := 8) (t := 510) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041477, A041477.P5585359810057735737.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A041477, A041477.P5585359810057735737.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
