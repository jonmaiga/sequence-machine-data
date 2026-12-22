import Prog.A042.A0427
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A042732: Numerators of continued fraction convergents to sqrt(896). -/
theorem A042732.anchor (n : ℕ) :
    (A042732 n : ℝ) = (GenContFract.of (√896 : ℝ)).nums n := by
  have hv : SequenceProof.SqrtCF.valid 896 29 [29, 26, 26, 29] [55, 4, 55, 1] = true := by decide +kernel
  rw [show (√896 : ℝ) = √((896 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.nums_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 29) (Ps := [29, 26, 26, 29]) (Qs := [55, 4, 55, 1]) (f := A042732) (u0 := 1) (u1 := 29)
    (s := 1) (K := 8) (L := 4) (L2 := 8) (t := 898) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A042732, A042732.P15455408135030896095.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A042732, A042732.P15455408135030896095.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
