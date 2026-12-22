import Prog.A041.A0410
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A041052: Numerators of continued fraction convergents to sqrt(32). -/
theorem A041052.anchor (n : ℕ) :
    (A041052 n : ℝ) = (GenContFract.of (√32 : ℝ)).nums n := by
  have hv : SequenceProof.SqrtCF.valid 32 5 [5, 2, 2, 5] [7, 4, 7, 1] = true := by decide +kernel
  rw [show (√32 : ℝ) = √((32 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.nums_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 5) (Ps := [5, 2, 2, 5]) (Qs := [7, 4, 7, 1]) (f := A041052) (u0 := 1) (u1 := 5)
    (s := 1) (K := 8) (L := 4) (L2 := 8) (t := 34) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041052, A041052.P7817640286924272138.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A041052, A041052.P7817640286924272138.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
