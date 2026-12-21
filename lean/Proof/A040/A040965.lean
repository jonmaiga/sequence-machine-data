import Prog.A040.A0409
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A040965: Continued fraction for sqrt(997): its head, then its partial denominators. -/
theorem A040965.anchor (n : ℕ) :
    (A040965 n : ℝ) = if n = 0 then (GenContFract.of (√997 : ℝ)).h else ((GenContFract.of (√997 : ℝ)).partDens.get? (n - 1)).getD 0 := by
  have hv : SequenceProof.SqrtCF.valid 997 31 [31, 5, 22, 16, 23, 25, 6, 25, 23, 16, 22, 5, 31] [36, 27, 19, 39, 12, 31, 31, 12, 39, 19, 27, 36, 1] = true := by decide +kernel
  rw [show (√997 : ℝ) = √((997 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.terms_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_terms (m := 31) (Ps := [31, 5, 22, 16, 23, 25, 6, 25, 23, 16, 22, 5, 31]) (Qs := [36, 27, 19, 39, 12, 31, 31, 12, 39, 19, 27, 36, 1]) (f := A040965) (K := 14) (L := 13)
    rfl (by norm_num) (by norm_num) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A040965, A040965.P18040460587395626798.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A040965, A040965.P18040460587395626798.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
