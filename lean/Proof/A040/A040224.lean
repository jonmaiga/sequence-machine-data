import Prog.A040.A0402
import Proof.Lib.ContFrac

/-- A040224: Continued fraction for sqrt(240): its head, then its partial denominators. -/
theorem A040224.anchor (n : ℕ) :
    (A040224 n : ℝ) = if n = 0 then (GenContFract.of (√240 : ℝ)).h else ((GenContFract.of (√240 : ℝ)).partDens.get? (n - 1)).getD 0 := by
  have hv : SequenceProof.SqrtCF.valid 240 15 [15, 15] [15, 1] = true := by decide +kernel
  rw [show (√240 : ℝ) = √((240 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.terms_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_terms (m := 15) (Ps := [15, 15]) (Qs := [15, 1]) (f := A040224) (K := 3) (L := 2)
    rfl (by norm_num) (by norm_num) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A040224, A040224.P3683499966529568118.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 2 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A040224, A040224.P3683499966529568118.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
