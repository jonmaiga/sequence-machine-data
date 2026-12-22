import Prog.A042.A0422
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A042200: Numerators of continued fraction convergents to sqrt(626). -/
theorem A042200.anchor (n : ℕ) :
    (A042200 n : ℝ) = (GenContFract.of (√626 : ℝ)).nums n := by
  have hv : SequenceProof.SqrtCF.valid 626 25 [25] [1] = true := by decide +kernel
  rw [show (√626 : ℝ) = √((626 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.nums_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 25) (Ps := [25]) (Qs := [1]) (f := A042200) (u0 := 1) (u1 := 25)
    (s := 1) (K := 2) (L := 1) (L2 := 2) (t := 50) (d := -1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A042200, A042200.P15125977422861060687.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A042200, A042200.P15125977422861060687.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
