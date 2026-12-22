import Prog.A042.A0425
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A042577: Denominators of continued fraction convergents to sqrt(817). -/
theorem A042577.anchor (n : ℕ) :
    (A042577 n : ℝ) = (GenContFract.of (√817 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 817 28 [28, 5, 19, 19, 5, 28] [33, 24, 19, 24, 33, 1] = true := by decide +kernel
  rw [show (√817 : ℝ) = √((817 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 28) (Ps := [28, 5, 19, 19, 5, 28]) (Qs := [33, 24, 19, 24, 33, 1]) (f := A042577) (u0 := 0) (u1 := 1)
    (s := 1) (K := 12) (L := 6) (L2 := 12) (t := 686) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A042577, A042577.P2724512202941748680.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A042577, A042577.P2724512202941748680.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
