import Prog.A010.A0101
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A010134: Continued fraction for sqrt(43): its head, then its partial denominators. -/
theorem A010134.anchor (n : ℕ) :
    (A010134 n : ℝ) = if n = 0 then (GenContFract.of (√43 : ℝ)).h else ((GenContFract.of (√43 : ℝ)).partDens.get? (n - 1)).getD 0 := by
  have hv : SequenceProof.SqrtCF.valid 43 6 [6, 1, 5, 4, 5, 5, 4, 5, 1, 6] [7, 6, 3, 9, 2, 9, 3, 6, 7, 1] = true := by decide +kernel
  rw [show (√43 : ℝ) = √((43 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.terms_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_terms (m := 6) (Ps := [6, 1, 5, 4, 5, 5, 4, 5, 1, 6]) (Qs := [7, 6, 3, 9, 2, 9, 3, 6, 7, 1]) (f := A010134) (K := 11) (L := 10)
    rfl (by norm_num) (by norm_num) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A010134, A010134.P10174421137026531401.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A010134, A010134.P10174421137026531401.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
