import Prog.A041.A0410
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A041046: Numerators of continued fraction convergents to sqrt(29). -/
theorem A041046.anchor (n : ℕ) :
    (A041046 n : ℝ) = (GenContFract.of (√29 : ℝ)).nums n := by
  have hv : SequenceProof.SqrtCF.valid 29 5 [5, 3, 2, 3, 5] [4, 5, 5, 4, 1] = true := by decide +kernel
  rw [show (√29 : ℝ) = √((29 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.nums_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 5) (Ps := [5, 3, 2, 3, 5]) (Qs := [4, 5, 5, 4, 1]) (f := A041046) (u0 := 1) (u1 := 5)
    (s := 1) (K := 10) (L := 5) (L2 := 10) (t := 140) (d := -1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041046, A041046.P13053106280925435480.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A041046, A041046.P13053106280925435480.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
