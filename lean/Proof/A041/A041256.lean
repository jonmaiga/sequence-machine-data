import Prog.A041.A0412
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A041256: Numerators of continued fraction convergents to sqrt(140). -/
theorem A041256.anchor (n : ℕ) :
    (A041256 n : ℝ) = (GenContFract.of (√140 : ℝ)).nums n := by
  have hv : SequenceProof.SqrtCF.valid 140 11 [11, 8, 8, 11] [19, 4, 19, 1] = true := by decide +kernel
  rw [show (√140 : ℝ) = √((140 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.nums_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 11) (Ps := [11, 8, 8, 11]) (Qs := [19, 4, 19, 1]) (f := A041256) (u0 := 1) (u1 := 11)
    (s := 1) (K := 8) (L := 4) (L2 := 8) (t := 142) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041256, A041256.P12051655751074874298.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A041256, A041256.P12051655751074874298.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
