import Prog.A041.A0410
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A041039: Denominators of continued fraction convergents to sqrt(24). -/
theorem A041039.anchor (n : ℕ) :
    (A041039 n : ℝ) = (GenContFract.of (√24 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 24 4 [4, 4] [8, 1] = true := by decide +kernel
  rw [show (√24 : ℝ) = √((24 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 4) (Ps := [4, 4]) (Qs := [8, 1]) (f := A041039) (u0 := 0) (u1 := 1)
    (s := 1) (K := 4) (L := 2) (L2 := 4) (t := 10) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041039, A041039.P11242654876068723159.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A041039, A041039.P11242654876068723159.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
