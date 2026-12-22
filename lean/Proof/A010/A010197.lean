import Prog.A010.A0101
import Proof.Lib.ContFrac

/-- A010197: Continued fraction for sqrt(138): its head, then its partial denominators. -/
theorem A010197.anchor (n : ℕ) :
    (A010197 n : ℝ) = if n = 0 then (GenContFract.of (√138 : ℝ)).h else ((GenContFract.of (√138 : ℝ)).partDens.get? (n - 1)).getD 0 := by
  have hv : SequenceProof.SqrtCF.valid 138 11 [11, 6, 6, 11] [17, 6, 17, 1] = true := by decide +kernel
  rw [show (√138 : ℝ) = √((138 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.terms_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_terms (m := 11) (Ps := [11, 6, 6, 11]) (Qs := [17, 6, 17, 1]) (f := A010197) (K := 5) (L := 4)
    rfl (by norm_num) (by norm_num) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A010197, A010197.P13305100349425232448.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 4 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A010197, A010197.P13305100349425232448.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
