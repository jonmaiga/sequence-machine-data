import Prog.A040.A0409
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A040954: Continued fraction for sqrt(986): its head, then its partial denominators. -/
theorem A040954.anchor (n : ℕ) :
    (A040954 n : ℝ) = if n = 0 then (GenContFract.of (√986 : ℝ)).h else ((GenContFract.of (√986 : ℝ)).partDens.get? (n - 1)).getD 0 := by
  have hv : SequenceProof.SqrtCF.valid 986 31 [31, 19, 31] [25, 25, 1] = true := by decide +kernel
  rw [show (√986 : ℝ) = √((986 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.terms_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_terms (m := 31) (Ps := [31, 19, 31]) (Qs := [25, 25, 1]) (f := A040954) (K := 4) (L := 3)
    rfl (by norm_num) (by norm_num) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A040954, A040954.P11261132817050676625.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A040954, A040954.P11261132817050676625.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
