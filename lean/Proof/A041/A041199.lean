import Prog.A041.A0411
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A041199: Denominators of continued fraction convergents to sqrt(110). -/
theorem A041199.anchor (n : ℕ) :
    (A041199 n : ℝ) = (GenContFract.of (√110 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 110 10 [10, 10] [10, 1] = true := by decide +kernel
  rw [show (√110 : ℝ) = √((110 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 10) (Ps := [10, 10]) (Qs := [10, 1]) (f := A041199) (u0 := 0) (u1 := 1)
    (s := 1) (K := 4) (L := 2) (L2 := 4) (t := 42) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041199, A041199.P16928882617088267696.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A041199, A041199.P16928882617088267696.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
