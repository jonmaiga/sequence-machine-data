import Prog.A042.A0424
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A042499: Denominators of continued fraction convergents to sqrt(777). -/
theorem A042499.anchor (n : ℕ) :
    (A042499 n : ℝ) = (GenContFract.of (√777 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 777 27 [27, 21, 21, 27] [48, 7, 48, 1] = true := by decide +kernel
  rw [show (√777 : ℝ) = √((777 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 27) (Ps := [27, 21, 21, 27]) (Qs := [48, 7, 48, 1]) (f := A042499) (u0 := 0) (u1 := 1)
    (s := 1) (K := 8) (L := 4) (L2 := 8) (t := 446) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A042499, A042499.P4894747929712859761.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A042499, A042499.P4894747929712859761.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
