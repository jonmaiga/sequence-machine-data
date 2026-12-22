import Prog.A041.A0410
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A041016: Numerators of continued fraction convergents to sqrt(12). -/
theorem A041016.anchor (n : ℕ) :
    (A041016 n : ℝ) = (GenContFract.of (√12 : ℝ)).nums n := by
  have hv : SequenceProof.SqrtCF.valid 12 3 [3, 3] [3, 1] = true := by decide +kernel
  rw [show (√12 : ℝ) = √((12 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.nums_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 3) (Ps := [3, 3]) (Qs := [3, 1]) (f := A041016) (u0 := 1) (u1 := 3)
    (s := 1) (K := 4) (L := 2) (L2 := 4) (t := 14) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041016, A041016.P1779492219674426767.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A041016, A041016.P1779492219674426767.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
