import Prog.A041.A0410
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A041056: Numerators of continued fraction convergents to sqrt(34). -/
theorem A041056.anchor (n : ℕ) :
    (A041056 n : ℝ) = (GenContFract.of (√34 : ℝ)).nums n := by
  have hv : SequenceProof.SqrtCF.valid 34 5 [5, 4, 4, 5] [9, 2, 9, 1] = true := by decide +kernel
  rw [show (√34 : ℝ) = √((34 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.nums_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 5) (Ps := [5, 4, 4, 5]) (Qs := [9, 2, 9, 1]) (f := A041056) (u0 := 1) (u1 := 5)
    (s := 1) (K := 8) (L := 4) (L2 := 8) (t := 70) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041056, A041056.P10987361652446679311.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A041056, A041056.P10987361652446679311.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
