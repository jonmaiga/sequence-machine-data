import Prog.A042.A0422
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A042219: Denominators of continued fraction convergents to sqrt(635). -/
theorem A042219.anchor (n : ℕ) :
    (A042219 n : ℝ) = (GenContFract.of (√635 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 635 25 [25, 25] [10, 1] = true := by decide +kernel
  rw [show (√635 : ℝ) = √((635 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 25) (Ps := [25, 25]) (Qs := [10, 1]) (f := A042219) (u0 := 0) (u1 := 1)
    (s := 1) (K := 4) (L := 2) (L2 := 4) (t := 252) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A042219, A042219.P2911627882861437895.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A042219, A042219.P2911627882861437895.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
