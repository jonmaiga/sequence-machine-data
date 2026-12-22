import Prog.A041.A0410
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A041099: Denominators of continued fraction convergents to sqrt(57). -/
theorem A041099.anchor (n : ℕ) :
    (A041099 n : ℝ) = (GenContFract.of (√57 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 57 7 [7, 1, 6, 6, 1, 7] [8, 7, 3, 7, 8, 1] = true := by decide +kernel
  rw [show (√57 : ℝ) = √((57 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 7) (Ps := [7, 1, 6, 6, 1, 7]) (Qs := [8, 7, 3, 7, 8, 1]) (f := A041099) (u0 := 0) (u1 := 1)
    (s := 1) (K := 12) (L := 6) (L2 := 12) (t := 302) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041099, A041099.P3414444133214525202.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A041099, A041099.P3414444133214525202.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
