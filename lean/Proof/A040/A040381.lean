import Prog.A040.A0403
import Proof.Lib.ContFrac

/-- A040381: Continued fraction for sqrt(402): its head, then its partial denominators. -/
theorem A040381.anchor (n : ℕ) :
    (A040381 n : ℝ) = if n = 0 then (GenContFract.of (√402 : ℝ)).h else ((GenContFract.of (√402 : ℝ)).partDens.get? (n - 1)).getD 0 := by
  have hv : SequenceProof.SqrtCF.valid 402 20 [20, 20] [2, 1] = true := by decide +kernel
  rw [show (√402 : ℝ) = √((402 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.terms_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_terms (m := 20) (Ps := [20, 20]) (Qs := [2, 1]) (f := A040381) (K := 3) (L := 2)
    rfl (by norm_num) (by norm_num) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A040381, A040381.P1841401139086004428.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 2 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A040381, A040381.P1841401139086004428.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
