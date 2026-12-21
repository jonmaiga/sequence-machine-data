import Prog.A040.A0400
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A040007: Continued fraction for sqrt(11): its head, then its partial denominators. -/
theorem A040007.anchor (n : ℕ) :
    (A040007 n : ℝ) = if n = 0 then (GenContFract.of (√11 : ℝ)).h else ((GenContFract.of (√11 : ℝ)).partDens.get? (n - 1)).getD 0 := by
  have hv : SequenceProof.SqrtCF.valid 11 3 [3, 3] [2, 1] = true := by decide +kernel
  rw [show (√11 : ℝ) = √((11 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.terms_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_terms (m := 3) (Ps := [3, 3]) (Qs := [2, 1]) (f := A040007) (K := 3) (L := 2)
    rfl (by norm_num) (by norm_num) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A040007, A040007.P13122378373294432007.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A040007, A040007.P13122378373294432007.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
