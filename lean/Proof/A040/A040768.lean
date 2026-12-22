import Prog.A040.A0407
import Proof.Lib.OgfRec
import Proof.Lib.ContFrac

/-- A040768: Continued fraction for sqrt(797): its head, then its partial denominators. -/
theorem A040768.anchor (n : ℕ) :
    (A040768 n : ℝ) = if n = 0 then (GenContFract.of (√797 : ℝ)).h else ((GenContFract.of (√797 : ℝ)).partDens.get? (n - 1)).getD 0 := by
  have hv : SequenceProof.SqrtCF.valid 797 28 [28, 24, 27, 25, 18, 26, 18, 25, 27, 24, 28] [13, 17, 4, 43, 11, 11, 43, 4, 17, 13, 1] = true := by decide +kernel
  rw [show (√797 : ℝ) = √((797 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.terms_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_terms (m := 28) (Ps := [28, 24, 27, 25, 18, 26, 18, 25, 27, 24, 28]) (Qs := [13, 17, 4, 43, 11, 11, 43, 4, 17, 13, 1]) (f := A040768) (K := 12) (L := 11)
    rfl (by norm_num) (by norm_num) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A040768, A040768.P16433854780117093533.a, SequenceMachineLib.memo_apply]
    rw [SequenceProof.ogf_eq_lags _ _ n (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.length_cons, List.length_nil, Nat.reduceAdd,
      Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero]
    ring
  · simp only [A040768, A040768.P16433854780117093533.a, SequenceMachineLib.memo_apply, SequenceProof.SqrtCF.ogf_eq_vals]
    revert n
    decide +kernel
