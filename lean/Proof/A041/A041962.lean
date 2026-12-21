import Prog.A041.A0419
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A041962: Numerators of continued fraction convergents to sqrt(504). -/
theorem A041962.anchor (n : ℕ) :
    (A041962 n : ℝ) = (GenContFract.of (√504 : ℝ)).nums n := by
  have hv : SequenceProof.SqrtCF.valid 504 22 [22, 18, 18, 22] [20, 9, 20, 1] = true := by decide +kernel
  rw [show (√504 : ℝ) = √((504 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.nums_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 22) (Ps := [22, 18, 18, 22]) (Qs := [20, 9, 20, 1]) (f := A041962) (u0 := 1) (u1 := 22)
    (s := 1) (K := 8) (L := 4) (L2 := 8) (t := 898) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041962, A041962.P17879111775999889029.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A041962, A041962.P17879111775999889029.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
