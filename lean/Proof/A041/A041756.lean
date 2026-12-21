import Prog.A041.A0417
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A041756: Numerators of continued fraction convergents to sqrt(398). -/
theorem A041756.anchor (n : ℕ) :
    (A041756 n : ℝ) = (GenContFract.of (√398 : ℝ)).nums n := by
  have hv : SequenceProof.SqrtCF.valid 398 19 [19, 18, 18, 19] [37, 2, 37, 1] = true := by decide +kernel
  rw [show (√398 : ℝ) = √((398 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.nums_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 19) (Ps := [19, 18, 18, 19]) (Qs := [37, 2, 37, 1]) (f := A041756) (u0 := 1) (u1 := 19)
    (s := 1) (K := 8) (L := 4) (L2 := 8) (t := 798) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041756, A041756.P13421003879157394400.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A041756, A041756.P13421003879157394400.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
