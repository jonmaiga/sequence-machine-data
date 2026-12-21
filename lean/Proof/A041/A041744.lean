import Prog.A041.A0417
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A041744: Numerators of continued fraction convergents to sqrt(392). -/
theorem A041744.anchor (n : ℕ) :
    (A041744 n : ℝ) = (GenContFract.of (√392 : ℝ)).nums n := by
  have hv : SequenceProof.SqrtCF.valid 392 19 [19, 12, 12, 19] [31, 8, 31, 1] = true := by decide +kernel
  rw [show (√392 : ℝ) = √((392 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.nums_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 19) (Ps := [19, 12, 12, 19]) (Qs := [31, 8, 31, 1]) (f := A041744) (u0 := 1) (u1 := 19)
    (s := 1) (K := 8) (L := 4) (L2 := 8) (t := 198) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041744, A041744.P1726871745005237483.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A041744, A041744.P1726871745005237483.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
