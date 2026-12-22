import Prog.A041.A0411
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A041172: Numerators of continued fraction convergents to sqrt(96). -/
theorem A041172.anchor (n : ℕ) :
    (A041172 n : ℝ) = (GenContFract.of (√96 : ℝ)).nums n := by
  have hv : SequenceProof.SqrtCF.valid 96 9 [9, 6, 6, 9] [15, 4, 15, 1] = true := by decide +kernel
  rw [show (√96 : ℝ) = √((96 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.nums_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 9) (Ps := [9, 6, 6, 9]) (Qs := [15, 4, 15, 1]) (f := A041172) (u0 := 1) (u1 := 9)
    (s := 1) (K := 8) (L := 4) (L2 := 8) (t := 98) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041172, A041172.P1231726723273878460.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A041172, A041172.P1231726723273878460.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
