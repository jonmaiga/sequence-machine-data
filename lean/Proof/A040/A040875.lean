import Prog.A040.A0408
import Proof.Lib.ContFrac

/-- A040875: Continued fraction for sqrt(906): its head, then its partial denominators. -/
theorem A040875.anchor (n : ℕ) :
    (A040875 n : ℝ) = if n = 0 then (GenContFract.of (√906 : ℝ)).h else ((GenContFract.of (√906 : ℝ)).partDens.get? (n - 1)).getD 0 := by
  have hv : SequenceProof.SqrtCF.valid 906 30 [30, 30] [6, 1] = true := by decide +kernel
  rw [show (√906 : ℝ) = √((906 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.terms_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_terms (m := 30) (Ps := [30, 30]) (Qs := [6, 1]) (f := A040875) (K := 3) (L := 2)
    rfl (by norm_num) (by norm_num) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A040875, A040875.P4468335248164453968.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 2 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A040875, A040875.P4468335248164453968.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
