import Prog.A042.A0421
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A042115: Denominators of continued fraction convergents to sqrt(582). -/
theorem A042115.anchor (n : ℕ) :
    (A042115 n : ℝ) = (GenContFract.of (√582 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 582 24 [24, 24] [6, 1] = true := by decide +kernel
  rw [show (√582 : ℝ) = √((582 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 24) (Ps := [24, 24]) (Qs := [6, 1]) (f := A042115) (u0 := 0) (u1 := 1)
    (s := 1) (K := 4) (L := 2) (L2 := 4) (t := 386) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A042115, A042115.P18221875790379452786.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A042115, A042115.P18221875790379452786.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
