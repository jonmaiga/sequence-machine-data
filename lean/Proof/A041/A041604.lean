import Prog.A041.A0416
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A041604: Numerators of continued fraction convergents to sqrt(320). -/
theorem A041604.anchor (n : ℕ) :
    (A041604 n : ℝ) = (GenContFract.of (√320 : ℝ)).nums n := by
  have hv : SequenceProof.SqrtCF.valid 320 17 [17, 14, 14, 17] [31, 4, 31, 1] = true := by decide +kernel
  rw [show (√320 : ℝ) = √((320 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.nums_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 17) (Ps := [17, 14, 14, 17]) (Qs := [31, 4, 31, 1]) (f := A041604) (u0 := 1) (u1 := 17)
    (s := 1) (K := 8) (L := 4) (L2 := 8) (t := 322) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041604, A041604.P15022431847190820657.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A041604, A041604.P15022431847190820657.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
