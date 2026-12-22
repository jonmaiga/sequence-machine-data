import Prog.A040.A0402
import Proof.Lib.ContFrac

/-- A040241: Continued fraction for sqrt(258): its head, then its partial denominators. -/
theorem A040241.anchor (n : ℕ) :
    (A040241 n : ℝ) = if n = 0 then (GenContFract.of (√258 : ℝ)).h else ((GenContFract.of (√258 : ℝ)).partDens.get? (n - 1)).getD 0 := by
  have hv : SequenceProof.SqrtCF.valid 258 16 [16, 16] [2, 1] = true := by decide +kernel
  rw [show (√258 : ℝ) = √((258 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.terms_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_terms (m := 16) (Ps := [16, 16]) (Qs := [2, 1]) (f := A040241) (K := 3) (L := 2)
    rfl (by norm_num) (by norm_num) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A040241, A040241.P9806758365808546532.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 2 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A040241, A040241.P9806758365808546532.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
