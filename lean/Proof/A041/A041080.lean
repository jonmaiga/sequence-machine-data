import Prog.A041.A0410
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A041080: Numerators of continued fraction convergents to sqrt(47). -/
theorem A041080.anchor (n : ℕ) :
    (A041080 n : ℝ) = (GenContFract.of (√47 : ℝ)).nums n := by
  have hv : SequenceProof.SqrtCF.valid 47 6 [6, 5, 5, 6] [11, 2, 11, 1] = true := by decide +kernel
  rw [show (√47 : ℝ) = √((47 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.nums_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 6) (Ps := [6, 5, 5, 6]) (Qs := [11, 2, 11, 1]) (f := A041080) (u0 := 1) (u1 := 6)
    (s := 1) (K := 8) (L := 4) (L2 := 8) (t := 96) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041080, A041080.P14017690875449900669.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A041080, A041080.P14017690875449900669.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
