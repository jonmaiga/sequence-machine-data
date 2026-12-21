import Prog.A041.A0418
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A041828: Numerators of continued fraction convergents to sqrt(435). -/
theorem A041828.anchor (n : ℕ) :
    (A041828 n : ℝ) = (GenContFract.of (√435 : ℝ)).nums n := by
  have hv : SequenceProof.SqrtCF.valid 435 20 [20, 15, 15, 20] [35, 6, 35, 1] = true := by decide +kernel
  rw [show (√435 : ℝ) = √((435 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.nums_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 20) (Ps := [20, 15, 15, 20]) (Qs := [35, 6, 35, 1]) (f := A041828) (u0 := 1) (u1 := 20)
    (s := 1) (K := 8) (L := 4) (L2 := 8) (t := 292) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041828, A041828.P6166197639257845528.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A041828, A041828.P6166197639257845528.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
