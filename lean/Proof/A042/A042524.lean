import Prog.A042.A0425
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A042524: Numerators of continued fraction convergents to sqrt(791). -/
theorem A042524.anchor (n : ℕ) :
    (A042524 n : ℝ) = (GenContFract.of (√791 : ℝ)).nums n := by
  have hv : SequenceProof.SqrtCF.valid 791 28 [28, 28] [7, 1] = true := by decide +kernel
  rw [show (√791 : ℝ) = √((791 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.nums_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 28) (Ps := [28, 28]) (Qs := [7, 1]) (f := A042524) (u0 := 1) (u1 := 28)
    (s := 1) (K := 4) (L := 2) (L2 := 4) (t := 450) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A042524, A042524.P15946178272617405046.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A042524, A042524.P15946178272617405046.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
