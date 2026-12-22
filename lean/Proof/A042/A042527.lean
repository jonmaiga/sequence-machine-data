import Prog.A042.A0425
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A042527: Denominators of continued fraction convergents to sqrt(792). -/
theorem A042527.anchor (n : ℕ) :
    (A042527 n : ℝ) = (GenContFract.of (√792 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 792 28 [28, 28] [8, 1] = true := by decide +kernel
  rw [show (√792 : ℝ) = √((792 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 28) (Ps := [28, 28]) (Qs := [8, 1]) (f := A042527) (u0 := 0) (u1 := 1)
    (s := 1) (K := 4) (L := 2) (L2 := 4) (t := 394) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A042527, A042527.P13284488342002944513.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A042527, A042527.P13284488342002944513.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
