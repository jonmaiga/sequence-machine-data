import Prog.A040.A0403
import Proof.Lib.ContFrac

/-- A040308: Continued fraction for sqrt(327): its head, then its partial denominators. -/
theorem A040308.anchor (n : ℕ) :
    (A040308 n : ℝ) = if n = 0 then (GenContFract.of (√327 : ℝ)).h else ((GenContFract.of (√327 : ℝ)).partDens.get? (n - 1)).getD 0 := by
  have hv : SequenceProof.SqrtCF.valid 327 18 [18, 18] [3, 1] = true := by decide +kernel
  rw [show (√327 : ℝ) = √((327 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.terms_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_terms (m := 18) (Ps := [18, 18]) (Qs := [3, 1]) (f := A040308) (K := 3) (L := 2)
    rfl (by norm_num) (by norm_num) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A040308, A040308.P7459999029361507840.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 2 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A040308, A040308.P7459999029361507840.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
