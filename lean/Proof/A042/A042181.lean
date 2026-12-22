import Prog.A042.A0421
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A042181: Denominators of continued fraction convergents to sqrt(615). -/
theorem A042181.anchor (n : ℕ) :
    (A042181 n : ℝ) = (GenContFract.of (√615 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 615 24 [24, 15, 15, 24] [39, 10, 39, 1] = true := by decide +kernel
  rw [show (√615 : ℝ) = √((615 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 24) (Ps := [24, 15, 15, 24]) (Qs := [39, 10, 39, 1]) (f := A042181) (u0 := 0) (u1 := 1)
    (s := 1) (K := 8) (L := 4) (L2 := 8) (t := 248) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A042181, A042181.P6888673851440906051.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A042181, A042181.P6888673851440906051.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
