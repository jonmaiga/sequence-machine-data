import Prog.A040.A0405
import Proof.Lib.ContFrac

/-- A040565: Continued fraction for sqrt(590): its head, then its partial denominators. -/
theorem A040565.anchor (n : ℕ) :
    (A040565 n : ℝ) = if n = 0 then (GenContFract.of (√590 : ℝ)).h else ((GenContFract.of (√590 : ℝ)).partDens.get? (n - 1)).getD 0 := by
  have hv : SequenceProof.SqrtCF.valid 590 24 [24, 18, 20, 20, 18, 24] [14, 19, 10, 19, 14, 1] = true := by decide +kernel
  rw [show (√590 : ℝ) = √((590 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.terms_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_terms (m := 24) (Ps := [24, 18, 20, 20, 18, 24]) (Qs := [14, 19, 10, 19, 14, 1]) (f := A040565) (K := 7) (L := 6)
    rfl (by norm_num) (by norm_num) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A040565, A040565.P2629617294285342621.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 6 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A040565, A040565.P2629617294285342621.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
