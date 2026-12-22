import Prog.A042.A0424
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A042484: Numerators of continued fraction convergents to sqrt(770). -/
theorem A042484.anchor (n : ℕ) :
    (A042484 n : ℝ) = (GenContFract.of (√770 : ℝ)).nums n := by
  have hv : SequenceProof.SqrtCF.valid 770 27 [27, 14, 14, 27] [41, 14, 41, 1] = true := by decide +kernel
  rw [show (√770 : ℝ) = √((770 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.nums_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 27) (Ps := [27, 14, 14, 27]) (Qs := [41, 14, 41, 1]) (f := A042484) (u0 := 1) (u1 := 27)
    (s := 1) (K := 8) (L := 4) (L2 := 8) (t := 222) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A042484, A042484.P17974490404640590287.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A042484, A042484.P17974490404640590287.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
