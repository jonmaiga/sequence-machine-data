import Prog.A041.A0417
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A041720: Numerators of continued fraction convergents to sqrt(380). -/
theorem A041720.anchor (n : ℕ) :
    (A041720 n : ℝ) = (GenContFract.of (√380 : ℝ)).nums n := by
  have hv : SequenceProof.SqrtCF.valid 380 19 [19, 19] [19, 1] = true := by decide +kernel
  rw [show (√380 : ℝ) = √((380 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.nums_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 19) (Ps := [19, 19]) (Qs := [19, 1]) (f := A041720) (u0 := 1) (u1 := 19)
    (s := 1) (K := 4) (L := 2) (L2 := 4) (t := 78) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041720, A041720.P18147023330869356402.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A041720, A041720.P18147023330869356402.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
