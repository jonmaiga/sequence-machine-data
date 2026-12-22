import Prog.A041.A0419
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A041917: Denominators of continued fraction convergents to sqrt(480). -/
theorem A041917.anchor (n : ℕ) :
    (A041917 n : ℝ) = (GenContFract.of (√480 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 480 21 [21, 18, 18, 21] [39, 4, 39, 1] = true := by decide +kernel
  rw [show (√480 : ℝ) = √((480 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 21) (Ps := [21, 18, 18, 21]) (Qs := [39, 4, 39, 1]) (f := A041917) (u0 := 0) (u1 := 1)
    (s := 1) (K := 8) (L := 4) (L2 := 8) (t := 482) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041917, A041917.P16525780609299321376.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A041917, A041917.P16525780609299321376.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
