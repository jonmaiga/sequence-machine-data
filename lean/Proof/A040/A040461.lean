import Prog.A040.A0404
import Proof.Lib.ContFrac

/-- A040461: Continued fraction for sqrt(483): its head, then its partial denominators. -/
theorem A040461.anchor (n : ℕ) :
    (A040461 n : ℝ) = if n = 0 then (GenContFract.of (√483 : ℝ)).h else ((GenContFract.of (√483 : ℝ)).partDens.get? (n - 1)).getD 0 := by
  have hv : SequenceProof.SqrtCF.valid 483 21 [21, 21] [42, 1] = true := by decide +kernel
  rw [show (√483 : ℝ) = √((483 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.terms_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_terms (m := 21) (Ps := [21, 21]) (Qs := [42, 1]) (f := A040461) (K := 3) (L := 2)
    rfl (by norm_num) (by norm_num) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A040461, A040461.P11332886954534404026.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 2 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A040461, A040461.P11332886954534404026.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
