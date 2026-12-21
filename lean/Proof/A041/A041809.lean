import Prog.A041.A0418
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A041809: Denominators of continued fraction convergents to sqrt(425). -/
theorem A041809.anchor (n : ℕ) :
    (A041809 n : ℝ) = (GenContFract.of (√425 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 425 20 [20, 5, 11, 8, 11, 5, 20] [25, 16, 19, 19, 16, 25, 1] = true := by decide +kernel
  rw [show (√425 : ℝ) = √((425 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 20) (Ps := [20, 5, 11, 8, 11, 5, 20]) (Qs := [25, 16, 19, 19, 16, 25, 1]) (f := A041809) (u0 := 0) (u1 := 1)
    (s := 1) (K := 14) (L := 7) (L2 := 14) (t := 536) (d := -1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041809, A041809.P8043990229319318962.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A041809, A041809.P8043990229319318962.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
