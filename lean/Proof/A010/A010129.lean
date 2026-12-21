import Prog.A010.A0101
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A010129: Continued fraction for sqrt(31): its head, then its partial denominators. -/
theorem A010129.anchor (n : ℕ) :
    (A010129 n : ℝ) = if n = 0 then (GenContFract.of (√31 : ℝ)).h else ((GenContFract.of (√31 : ℝ)).partDens.get? (n - 1)).getD 0 := by
  have hv : SequenceProof.SqrtCF.valid 31 5 [5, 1, 4, 5, 5, 4, 1, 5] [6, 5, 3, 2, 3, 5, 6, 1] = true := by decide +kernel
  rw [show (√31 : ℝ) = √((31 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.terms_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_terms (m := 5) (Ps := [5, 1, 4, 5, 5, 4, 1, 5]) (Qs := [6, 5, 3, 2, 3, 5, 6, 1]) (f := A010129) (K := 9) (L := 8)
    rfl (by norm_num) (by norm_num) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A010129, A010129.P16408451583660702953.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A010129, A010129.P16408451583660702953.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
