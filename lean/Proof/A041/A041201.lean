import Prog.A041.A0412
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A041201: Denominators of continued fraction convergents to sqrt(111). -/
theorem A041201.anchor (n : ℕ) :
    (A041201 n : ℝ) = (GenContFract.of (√111 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 111 10 [10, 1, 9, 9, 1, 10] [11, 10, 3, 10, 11, 1] = true := by decide +kernel
  rw [show (√111 : ℝ) = √((111 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 10) (Ps := [10, 1, 9, 9, 1, 10]) (Qs := [11, 10, 3, 10, 11, 1]) (f := A041201) (u0 := 0) (u1 := 1)
    (s := 1) (K := 12) (L := 6) (L2 := 12) (t := 590) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041201, A041201.P15900998310027574853.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A041201, A041201.P15900998310027574853.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
