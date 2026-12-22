import Prog.A042.A0423
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A042399: Denominators of continued fraction convergents to sqrt(726). -/
theorem A042399.anchor (n : ℕ) :
    (A042399 n : ℝ) = (GenContFract.of (√726 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 726 26 [26, 24, 24, 26] [50, 3, 50, 1] = true := by decide +kernel
  rw [show (√726 : ℝ) = √((726 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 26) (Ps := [26, 24, 24, 26]) (Qs := [50, 3, 50, 1]) (f := A042399) (u0 := 0) (u1 := 1)
    (s := 1) (K := 8) (L := 4) (L2 := 8) (t := 970) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A042399, A042399.P5016787760246982243.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A042399, A042399.P5016787760246982243.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
