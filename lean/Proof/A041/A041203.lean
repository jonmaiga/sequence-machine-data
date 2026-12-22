import Prog.A041.A0412
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A041203: Denominators of continued fraction convergents to sqrt(112). -/
theorem A041203.anchor (n : ℕ) :
    (A041203 n : ℝ) = (GenContFract.of (√112 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 112 10 [10, 2, 7, 7, 2, 10] [12, 9, 7, 9, 12, 1] = true := by decide +kernel
  rw [show (√112 : ℝ) = √((112 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 10) (Ps := [10, 2, 7, 7, 2, 10]) (Qs := [12, 9, 7, 9, 12, 1]) (f := A041203) (u0 := 0) (u1 := 1)
    (s := 1) (K := 12) (L := 6) (L2 := 12) (t := 254) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041203, A041203.P7415950549964969979.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A041203, A041203.P7415950549964969979.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
