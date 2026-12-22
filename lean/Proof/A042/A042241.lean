import Prog.A042.A0422
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A042241: Denominators of continued fraction convergents to sqrt(646). -/
theorem A042241.anchor (n : ℕ) :
    (A042241 n : ℝ) = (GenContFract.of (√646 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 646 25 [25, 17, 17, 25] [21, 17, 21, 1] = true := by decide +kernel
  rw [show (√646 : ℝ) = √((646 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 25) (Ps := [25, 17, 17, 25]) (Qs := [21, 17, 21, 1]) (f := A042241) (u0 := 0) (u1 := 1)
    (s := 1) (K := 8) (L := 4) (L2 := 8) (t := 610) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A042241, A042241.P10541506499898557005.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A042241, A042241.P10541506499898557005.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
