import Prog.A042.A0420
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A042066: Numerators of continued fraction convergents to sqrt(557). -/
theorem A042066.anchor (n : ℕ) :
    (A042066 n : ℝ) = (GenContFract.of (√557 : ℝ)).nums n := by
  have hv : SequenceProof.SqrtCF.valid 557 23 [23, 5, 14, 5, 23] [28, 19, 19, 28, 1] = true := by decide +kernel
  rw [show (√557 : ℝ) = √((557 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.nums_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 23) (Ps := [23, 5, 14, 5, 23]) (Qs := [28, 19, 19, 28, 1]) (f := A042066) (u0 := 1) (u1 := 23)
    (s := 1) (K := 10) (L := 5) (L2 := 10) (t := 236) (d := -1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A042066, A042066.P2669181938479723561.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A042066, A042066.P2669181938479723561.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
