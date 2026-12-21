import Prog.A041.A0413
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A041308: Numerators of continued fraction convergents to sqrt(167). -/
theorem A041308.anchor (n : ℕ) :
    (A041308 n : ℝ) = (GenContFract.of (√167 : ℝ)).nums n := by
  have hv : SequenceProof.SqrtCF.valid 167 12 [12, 11, 11, 12] [23, 2, 23, 1] = true := by decide +kernel
  rw [show (√167 : ℝ) = √((167 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.nums_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 12) (Ps := [12, 11, 11, 12]) (Qs := [23, 2, 23, 1]) (f := A041308) (u0 := 1) (u1 := 12)
    (s := 1) (K := 8) (L := 4) (L2 := 8) (t := 336) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041308, A041308.P246045145565687197.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A041308, A041308.P246045145565687197.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
