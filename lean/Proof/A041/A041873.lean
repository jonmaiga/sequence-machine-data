import Prog.A041.A0418
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A041873: Denominators of continued fraction convergents to sqrt(458). -/
theorem A041873.anchor (n : ℕ) :
    (A041873 n : ℝ) = (GenContFract.of (√458 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 458 21 [21, 13, 21] [17, 17, 1] = true := by decide +kernel
  rw [show (√458 : ℝ) = √((458 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 21) (Ps := [21, 13, 21]) (Qs := [17, 17, 1]) (f := A041873) (u0 := 0) (u1 := 1)
    (s := 1) (K := 6) (L := 3) (L2 := 6) (t := 214) (d := -1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041873, A041873.P12579184603507606214.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A041873, A041873.P12579184603507606214.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
