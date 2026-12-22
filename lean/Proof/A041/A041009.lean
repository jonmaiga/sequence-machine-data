import Prog.A041.A0410
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A041009: Denominators of continued fraction convergents to sqrt(7). -/
theorem A041009.anchor (n : ℕ) :
    (A041009 n : ℝ) = (GenContFract.of (√7 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 7 2 [2, 1, 1, 2] [3, 2, 3, 1] = true := by decide +kernel
  rw [show (√7 : ℝ) = √((7 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 2) (Ps := [2, 1, 1, 2]) (Qs := [3, 2, 3, 1]) (f := A041009) (u0 := 0) (u1 := 1)
    (s := 1) (K := 8) (L := 4) (L2 := 8) (t := 16) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041009, A041009.P8962225281052568448.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A041009, A041009.P8962225281052568448.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
