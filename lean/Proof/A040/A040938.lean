import Prog.A040.A0409
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A040938: Continued fraction for sqrt(970): its head, then its partial denominators. -/
theorem A040938.anchor (n : ℕ) :
    (A040938 n : ℝ) = if n = 0 then (GenContFract.of (√970 : ℝ)).h else ((GenContFract.of (√970 : ℝ)).partDens.get? (n - 1)).getD 0 := by
  have hv : SequenceProof.SqrtCF.valid 970 31 [31, 23, 26, 28, 3, 28, 26, 23, 31] [9, 49, 6, 31, 31, 6, 49, 9, 1] = true := by decide +kernel
  rw [show (√970 : ℝ) = √((970 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.terms_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_terms (m := 31) (Ps := [31, 23, 26, 28, 3, 28, 26, 23, 31]) (Qs := [9, 49, 6, 31, 31, 6, 49, 9, 1]) (f := A040938) (K := 10) (L := 9)
    rfl (by norm_num) (by norm_num) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A040938, A040938.P11032802044006233254.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A040938, A040938.P11032802044006233254.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
