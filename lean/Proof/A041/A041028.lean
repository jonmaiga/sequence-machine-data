import Prog.A041.A0410
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A041028: Numerators of continued fraction convergents to sqrt(19). -/
theorem A041028.anchor (n : ℕ) :
    (A041028 n : ℝ) = (GenContFract.of (√19 : ℝ)).nums n := by
  have hv : SequenceProof.SqrtCF.valid 19 4 [4, 2, 3, 3, 2, 4] [3, 5, 2, 5, 3, 1] = true := by decide +kernel
  rw [show (√19 : ℝ) = √((19 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.nums_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 4) (Ps := [4, 2, 3, 3, 2, 4]) (Qs := [3, 5, 2, 5, 3, 1]) (f := A041028) (u0 := 1) (u1 := 4)
    (s := 1) (K := 12) (L := 6) (L2 := 12) (t := 340) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041028, A041028.P11472096528460705714.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A041028, A041028.P11472096528460705714.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
