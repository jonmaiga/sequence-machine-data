import Prog.A042.A0427
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A042731: Denominators of continued fraction convergents to sqrt(895). -/
theorem A042731.anchor (n : ℕ) :
    (A042731 n : ℝ) = (GenContFract.of (√895 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 895 29 [29, 25, 25, 29] [54, 5, 54, 1] = true := by decide +kernel
  rw [show (√895 : ℝ) = √((895 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 29) (Ps := [29, 25, 25, 29]) (Qs := [54, 5, 54, 1]) (f := A042731) (u0 := 0) (u1 := 1)
    (s := 1) (K := 8) (L := 4) (L2 := 8) (t := 718) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A042731, A042731.P6667880933139506347.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A042731, A042731.P6667880933139506347.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
