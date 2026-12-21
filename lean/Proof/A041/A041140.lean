import Prog.A041.A0411
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A041140: Numerators of continued fraction convergents to sqrt(79). -/
theorem A041140.anchor (n : ℕ) :
    (A041140 n : ℝ) = (GenContFract.of (√79 : ℝ)).nums n := by
  have hv : SequenceProof.SqrtCF.valid 79 8 [8, 7, 7, 8] [15, 2, 15, 1] = true := by decide +kernel
  rw [show (√79 : ℝ) = √((79 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.nums_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 8) (Ps := [8, 7, 7, 8]) (Qs := [15, 2, 15, 1]) (f := A041140) (u0 := 1) (u1 := 8)
    (s := 1) (K := 8) (L := 4) (L2 := 8) (t := 160) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041140, A041140.P11595351461707793503.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A041140, A041140.P11595351461707793503.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
