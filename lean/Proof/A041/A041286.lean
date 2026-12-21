import Prog.A041.A0412
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A041286: Numerators of continued fraction convergents to sqrt(156). -/
theorem A041286.anchor (n : ℕ) :
    (A041286 n : ℝ) = (GenContFract.of (√156 : ℝ)).nums n := by
  have hv : SequenceProof.SqrtCF.valid 156 12 [12, 12] [12, 1] = true := by decide +kernel
  rw [show (√156 : ℝ) = √((156 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.nums_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 12) (Ps := [12, 12]) (Qs := [12, 1]) (f := A041286) (u0 := 1) (u1 := 12)
    (s := 1) (K := 4) (L := 2) (L2 := 4) (t := 50) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041286, A041286.P11594212536033238534.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A041286, A041286.P11594212536033238534.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
