import Prog.A040.A0408
import Proof.Lib.ContFrac

/-- A040813: Continued fraction for sqrt(843): its head, then its partial denominators. -/
theorem A040813.anchor (n : ℕ) :
    (A040813 n : ℝ) = if n = 0 then (GenContFract.of (√843 : ℝ)).h else ((GenContFract.of (√843 : ℝ)).partDens.get? (n - 1)).getD 0 := by
  have hv : SequenceProof.SqrtCF.valid 843 29 [29, 29] [2, 1] = true := by decide +kernel
  rw [show (√843 : ℝ) = √((843 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.terms_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_terms (m := 29) (Ps := [29, 29]) (Qs := [2, 1]) (f := A040813) (K := 3) (L := 2)
    rfl (by norm_num) (by norm_num) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A040813, A040813.P18198025913009035077.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 2 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A040813, A040813.P18198025913009035077.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
