import Prog.A042.A0429
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A042911: Denominators of continued fraction convergents to sqrt(987). -/
theorem A042911.anchor (n : ℕ) :
    (A042911 n : ℝ) = (GenContFract.of (√987 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 987 31 [31, 21, 21, 31] [26, 21, 26, 1] = true := by decide +kernel
  rw [show (√987 : ℝ) = √((987 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 31) (Ps := [31, 21, 21, 31]) (Qs := [26, 21, 26, 1]) (f := A042911) (u0 := 0) (u1 := 1)
    (s := 1) (K := 8) (L := 4) (L2 := 8) (t := 754) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A042911, A042911.P14974044718646576583.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A042911, A042911.P14974044718646576583.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
