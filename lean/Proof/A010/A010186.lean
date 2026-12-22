import Prog.A010.A0101
import Proof.Lib.ContFrac

/-- A010186: Continued fraction for sqrt(125): its head, then its partial denominators. -/
theorem A010186.anchor (n : ℕ) :
    (A010186 n : ℝ) = if n = 0 then (GenContFract.of (√125 : ℝ)).h else ((GenContFract.of (√125 : ℝ)).partDens.get? (n - 1)).getD 0 := by
  have hv : SequenceProof.SqrtCF.valid 125 11 [11, 9, 2, 9, 11] [4, 11, 11, 4, 1] = true := by decide +kernel
  rw [show (√125 : ℝ) = √((125 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.terms_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_terms (m := 11) (Ps := [11, 9, 2, 9, 11]) (Qs := [4, 11, 11, 4, 1]) (f := A010186) (K := 6) (L := 5)
    rfl (by norm_num) (by norm_num) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A010186, A010186.P3851931292454270778.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 5 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A010186, A010186.P3851931292454270778.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
