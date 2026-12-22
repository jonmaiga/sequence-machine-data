import Prog.A040.A0408
import Proof.Lib.ContFrac

/-- A040825: Continued fraction for sqrt(855): its head, then its partial denominators. -/
theorem A040825.anchor (n : ℕ) :
    (A040825 n : ℝ) = if n = 0 then (GenContFract.of (√855 : ℝ)).h else ((GenContFract.of (√855 : ℝ)).partDens.get? (n - 1)).getD 0 := by
  have hv : SequenceProof.SqrtCF.valid 855 29 [29, 27, 27, 29] [14, 9, 14, 1] = true := by decide +kernel
  rw [show (√855 : ℝ) = √((855 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.terms_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_terms (m := 29) (Ps := [29, 27, 27, 29]) (Qs := [14, 9, 14, 1]) (f := A040825) (K := 5) (L := 4)
    rfl (by norm_num) (by norm_num) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A040825, A040825.P17899073690986763746.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 4 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A040825, A040825.P17899073690986763746.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
