import Prog.A041.A0419
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A041902: Numerators of continued fraction convergents to sqrt(473). -/
theorem A041902.anchor (n : ℕ) :
    (A041902 n : ℝ) = (GenContFract.of (√473 : ℝ)).nums n := by
  have hv : SequenceProof.SqrtCF.valid 473 21 [21, 11, 11, 21] [32, 11, 32, 1] = true := by decide +kernel
  rw [show (√473 : ℝ) = √((473 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.nums_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 21) (Ps := [21, 11, 11, 21]) (Qs := [32, 11, 32, 1]) (f := A041902) (u0 := 1) (u1 := 21)
    (s := 1) (K := 8) (L := 4) (L2 := 8) (t := 174) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041902, A041902.P12053289279023884228.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A041902, A041902.P12053289279023884228.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
