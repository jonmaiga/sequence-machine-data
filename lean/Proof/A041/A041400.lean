import Prog.A041.A0414
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A041400: Numerators of continued fraction convergents to sqrt(215). -/
theorem A041400.anchor (n : ℕ) :
    (A041400 n : ℝ) = (GenContFract.of (√215 : ℝ)).nums n := by
  have hv : SequenceProof.SqrtCF.valid 215 14 [14, 5, 5, 14] [19, 10, 19, 1] = true := by decide +kernel
  rw [show (√215 : ℝ) = √((215 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.nums_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 14) (Ps := [14, 5, 5, 14]) (Qs := [19, 10, 19, 1]) (f := A041400) (u0 := 1) (u1 := 14)
    (s := 1) (K := 8) (L := 4) (L2 := 8) (t := 88) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041400, A041400.P10299048253687422891.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A041400, A041400.P10299048253687422891.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
