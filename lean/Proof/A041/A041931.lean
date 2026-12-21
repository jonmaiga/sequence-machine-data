import Prog.A041.A0419
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A041931: Denominators of continued fraction convergents to sqrt(488). -/
theorem A041931.anchor (n : ℕ) :
    (A041931 n : ℝ) = (GenContFract.of (√488 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 488 22 [22, 22] [4, 1] = true := by decide +kernel
  rw [show (√488 : ℝ) = √((488 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 22) (Ps := [22, 22]) (Qs := [4, 1]) (f := A041931) (u0 := 0) (u1 := 1)
    (s := 1) (K := 4) (L := 2) (L2 := 4) (t := 486) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041931, A041931.P14920958433840631375.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A041931, A041931.P14920958433840631375.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
