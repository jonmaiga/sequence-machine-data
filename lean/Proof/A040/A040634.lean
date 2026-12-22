import Prog.A040.A0406
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A040634: Continued fraction for sqrt(660): its head, then its partial denominators. -/
theorem A040634.anchor (n : ℕ) :
    (A040634 n : ℝ) = if n = 0 then (GenContFract.of (√660 : ℝ)).h else ((GenContFract.of (√660 : ℝ)).partDens.get? (n - 1)).getD 0 := by
  have hv : SequenceProof.SqrtCF.valid 660 25 [25, 10, 22, 22, 10, 25] [35, 16, 11, 16, 35, 1] = true := by decide +kernel
  rw [show (√660 : ℝ) = √((660 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.terms_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_terms (m := 25) (Ps := [25, 10, 22, 22, 10, 25]) (Qs := [35, 16, 11, 16, 35, 1]) (f := A040634) (K := 7) (L := 6)
    rfl (by norm_num) (by norm_num) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A040634, A040634.P7650856322427721983.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A040634, A040634.P7650856322427721983.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
