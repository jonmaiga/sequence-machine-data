import Prog.A041.A0411
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A041101: Denominators of continued fraction convergents to sqrt(58). -/
theorem A041101.anchor (n : ℕ) :
    (A041101 n : ℝ) = (GenContFract.of (√58 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 58 7 [7, 2, 4, 3, 4, 2, 7] [9, 6, 7, 7, 6, 9, 1] = true := by decide +kernel
  rw [show (√58 : ℝ) = √((58 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 7) (Ps := [7, 2, 4, 3, 4, 2, 7]) (Qs := [9, 6, 7, 7, 6, 9, 1]) (f := A041101) (u0 := 0) (u1 := 1)
    (s := 1) (K := 14) (L := 7) (L2 := 14) (t := 198) (d := -1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041101, A041101.P2285088813857159959.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A041101, A041101.P2285088813857159959.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
