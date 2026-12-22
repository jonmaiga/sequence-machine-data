import Prog.A040.A0400
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A040037: Continued fraction for sqrt(44): its head, then its partial denominators. -/
theorem A040037.anchor (n : ℕ) :
    (A040037 n : ℝ) = if n = 0 then (GenContFract.of (√44 : ℝ)).h else ((GenContFract.of (√44 : ℝ)).partDens.get? (n - 1)).getD 0 := by
  have hv : SequenceProof.SqrtCF.valid 44 6 [6, 2, 3, 4, 4, 3, 2, 6] [8, 5, 7, 4, 7, 5, 8, 1] = true := by decide +kernel
  rw [show (√44 : ℝ) = √((44 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.terms_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_terms (m := 6) (Ps := [6, 2, 3, 4, 4, 3, 2, 6]) (Qs := [8, 5, 7, 4, 7, 5, 8, 1]) (f := A040037) (K := 9) (L := 8)
    rfl (by norm_num) (by norm_num) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A040037, A040037.P16747584980588374139.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A040037, A040037.P16747584980588374139.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
