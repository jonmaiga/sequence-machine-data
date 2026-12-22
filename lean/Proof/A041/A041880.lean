import Prog.A041.A0418
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A041880: Numerators of continued fraction convergents to sqrt(462). -/
theorem A041880.anchor (n : ℕ) :
    (A041880 n : ℝ) = (GenContFract.of (√462 : ℝ)).nums n := by
  have hv : SequenceProof.SqrtCF.valid 462 21 [21, 21] [21, 1] = true := by decide +kernel
  rw [show (√462 : ℝ) = √((462 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.nums_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 21) (Ps := [21, 21]) (Qs := [21, 1]) (f := A041880) (u0 := 1) (u1 := 21)
    (s := 1) (K := 4) (L := 2) (L2 := 4) (t := 86) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041880, A041880.P2088595496637560564.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A041880, A041880.P2088595496637560564.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
