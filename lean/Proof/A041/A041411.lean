import Prog.A041.A0414
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A041411: Denominators of continued fraction convergents to sqrt(220). -/
theorem A041411.anchor (n : ℕ) :
    (A041411 n : ℝ) = (GenContFract.of (√220 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 220 14 [14, 10, 10, 14] [24, 5, 24, 1] = true := by decide +kernel
  rw [show (√220 : ℝ) = √((220 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 14) (Ps := [14, 10, 10, 14]) (Qs := [24, 5, 24, 1]) (f := A041411) (u0 := 0) (u1 := 1)
    (s := 1) (K := 8) (L := 4) (L2 := 8) (t := 178) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041411, A041411.P10623429144998823910.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A041411, A041411.P10623429144998823910.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
