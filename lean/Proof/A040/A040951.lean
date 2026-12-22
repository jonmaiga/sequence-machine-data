import Prog.A040.A0409
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A040951: Continued fraction for sqrt(983): its head, then its partial denominators. -/
theorem A040951.anchor (n : ℕ) :
    (A040951 n : ℝ) = if n = 0 then (GenContFract.of (√983 : ℝ)).h else ((GenContFract.of (√983 : ℝ)).partDens.get? (n - 1)).getD 0 := by
  have hv : SequenceProof.SqrtCF.valid 983 31 [31, 13, 24, 31, 31, 24, 13, 31] [22, 37, 11, 2, 11, 37, 22, 1] = true := by decide +kernel
  rw [show (√983 : ℝ) = √((983 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.terms_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_terms (m := 31) (Ps := [31, 13, 24, 31, 31, 24, 13, 31]) (Qs := [22, 37, 11, 2, 11, 37, 22, 1]) (f := A040951) (K := 9) (L := 8)
    rfl (by norm_num) (by norm_num) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A040951, A040951.P602105326527027200.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A040951, A040951.P602105326527027200.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
