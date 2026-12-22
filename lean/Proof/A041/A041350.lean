import Prog.A041.A0413
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A041350: Numerators of continued fraction convergents to sqrt(189). -/
theorem A041350.anchor (n : ℕ) :
    (A041350 n : ℝ) = (GenContFract.of (√189 : ℝ)).nums n := by
  have hv : SequenceProof.SqrtCF.valid 189 13 [13, 7, 7, 13] [20, 7, 20, 1] = true := by decide +kernel
  rw [show (√189 : ℝ) = √((189 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.nums_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 13) (Ps := [13, 7, 7, 13]) (Qs := [20, 7, 20, 1]) (f := A041350) (u0 := 1) (u1 := 13)
    (s := 1) (K := 8) (L := 4) (L2 := 8) (t := 110) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041350, A041350.P9629281473684023496.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A041350, A041350.P9629281473684023496.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
