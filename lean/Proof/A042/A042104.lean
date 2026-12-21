import Prog.A042.A0421
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A042104: Numerators of continued fraction convergents to sqrt(577). -/
theorem A042104.anchor (n : ℕ) :
    (A042104 n : ℝ) = (GenContFract.of (√577 : ℝ)).nums n := by
  have hv : SequenceProof.SqrtCF.valid 577 24 [24] [1] = true := by decide +kernel
  rw [show (√577 : ℝ) = √((577 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.nums_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 24) (Ps := [24]) (Qs := [1]) (f := A042104) (u0 := 1) (u1 := 24)
    (s := 1) (K := 2) (L := 1) (L2 := 2) (t := 48) (d := -1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A042104, A042104.P11014654839049650762.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A042104, A042104.P11014654839049650762.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
