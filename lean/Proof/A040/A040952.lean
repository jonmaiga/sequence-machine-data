import Prog.A040.A0409
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A040952: Continued fraction for sqrt(984): its head, then its partial denominators. -/
theorem A040952.anchor (n : ℕ) :
    (A040952 n : ℝ) = if n = 0 then (GenContFract.of (√984 : ℝ)).h else ((GenContFract.of (√984 : ℝ)).partDens.get? (n - 1)).getD 0 := by
  have hv : SequenceProof.SqrtCF.valid 984 31 [31, 15, 18, 22, 28, 28, 22, 18, 15, 31] [23, 33, 20, 25, 8, 25, 20, 33, 23, 1] = true := by decide +kernel
  rw [show (√984 : ℝ) = √((984 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.terms_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_terms (m := 31) (Ps := [31, 15, 18, 22, 28, 28, 22, 18, 15, 31]) (Qs := [23, 33, 20, 25, 8, 25, 20, 33, 23, 1]) (f := A040952) (K := 11) (L := 10)
    rfl (by norm_num) (by norm_num) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A040952, A040952.P3587023971906073595.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A040952, A040952.P3587023971906073595.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
