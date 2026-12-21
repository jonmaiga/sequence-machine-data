import Prog.A041.A0414
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A041423: Denominators of continued fraction convergents to sqrt(227). -/
theorem A041423.anchor (n : ℕ) :
    (A041423 n : ℝ) = (GenContFract.of (√227 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 227 15 [15, 15] [2, 1] = true := by decide +kernel
  rw [show (√227 : ℝ) = √((227 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 15) (Ps := [15, 15]) (Qs := [2, 1]) (f := A041423) (u0 := 0) (u1 := 1)
    (s := 1) (K := 4) (L := 2) (L2 := 4) (t := 452) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041423, A041423.P16685667375943489801.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A041423, A041423.P16685667375943489801.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
