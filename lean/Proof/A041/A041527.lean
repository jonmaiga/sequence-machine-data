import Prog.A041.A0415
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A041527: Denominators of continued fraction convergents to sqrt(280). -/
theorem A041527.anchor (n : ℕ) :
    (A041527 n : ℝ) = (GenContFract.of (√280 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 280 16 [16, 8, 10, 10, 8, 16] [24, 9, 20, 9, 24, 1] = true := by decide +kernel
  rw [show (√280 : ℝ) = √((280 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 16) (Ps := [16, 8, 10, 10, 8, 16]) (Qs := [24, 9, 20, 9, 24, 1]) (f := A041527) (u0 := 0) (u1 := 1)
    (s := 1) (K := 12) (L := 6) (L2 := 12) (t := 502) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041527, A041527.P7011761153782652071.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A041527, A041527.P7011761153782652071.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
