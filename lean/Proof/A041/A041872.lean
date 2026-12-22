import Prog.A041.A0418
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A041872: Numerators of continued fraction convergents to sqrt(458). -/
theorem A041872.anchor (n : ℕ) :
    (A041872 n : ℝ) = (GenContFract.of (√458 : ℝ)).nums n := by
  have hv : SequenceProof.SqrtCF.valid 458 21 [21, 13, 21] [17, 17, 1] = true := by decide +kernel
  rw [show (√458 : ℝ) = √((458 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.nums_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 21) (Ps := [21, 13, 21]) (Qs := [17, 17, 1]) (f := A041872) (u0 := 1) (u1 := 21)
    (s := 1) (K := 6) (L := 3) (L2 := 6) (t := 214) (d := -1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041872, A041872.P965326051393072569.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A041872, A041872.P965326051393072569.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
