import Prog.A042.A0425
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A042526: Numerators of continued fraction convergents to sqrt(792). -/
theorem A042526.anchor (n : ℕ) :
    (A042526 n : ℝ) = (GenContFract.of (√792 : ℝ)).nums n := by
  have hv : SequenceProof.SqrtCF.valid 792 28 [28, 28] [8, 1] = true := by decide +kernel
  rw [show (√792 : ℝ) = √((792 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.nums_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 28) (Ps := [28, 28]) (Qs := [8, 1]) (f := A042526) (u0 := 1) (u1 := 28)
    (s := 1) (K := 4) (L := 2) (L2 := 4) (t := 394) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A042526, A042526.P15234561958344793271.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A042526, A042526.P15234561958344793271.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
