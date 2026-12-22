import Prog.A041.A0411
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A041137: Denominators of continued fraction convergents to sqrt(77). -/
theorem A041137.anchor (n : ℕ) :
    (A041137 n : ℝ) = (GenContFract.of (√77 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 77 8 [8, 5, 7, 7, 5, 8] [13, 4, 7, 4, 13, 1] = true := by decide +kernel
  rw [show (√77 : ℝ) = √((77 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 8) (Ps := [8, 5, 7, 7, 5, 8]) (Qs := [13, 4, 7, 4, 13, 1]) (f := A041137) (u0 := 0) (u1 := 1)
    (s := 1) (K := 12) (L := 6) (L2 := 12) (t := 702) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041137, A041137.P16163489187999476702.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A041137, A041137.P16163489187999476702.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
