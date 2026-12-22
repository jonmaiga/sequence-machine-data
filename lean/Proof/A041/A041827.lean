import Prog.A041.A0418
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A041827: Denominators of continued fraction convergents to sqrt(434). -/
theorem A041827.anchor (n : ℕ) :
    (A041827 n : ℝ) = (GenContFract.of (√434 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 434 20 [20, 14, 14, 20] [34, 7, 34, 1] = true := by decide +kernel
  rw [show (√434 : ℝ) = √((434 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 20) (Ps := [20, 14, 14, 20]) (Qs := [34, 7, 34, 1]) (f := A041827) (u0 := 0) (u1 := 1)
    (s := 1) (K := 8) (L := 4) (L2 := 8) (t := 250) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041827, A041827.P12707940640925670004.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A041827, A041827.P12707940640925670004.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
