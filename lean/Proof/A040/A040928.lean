import Prog.A040.A0409
import Proof.Lib.ContFrac

/-- A040928: Continued fraction for sqrt(959): its head, then its partial denominators. -/
theorem A040928.anchor (n : ℕ) :
    (A040928 n : ℝ) = if n = 0 then (GenContFract.of (√959 : ℝ)).h else ((GenContFract.of (√959 : ℝ)).partDens.get? (n - 1)).getD 0 := by
  have hv : SequenceProof.SqrtCF.valid 959 30 [30, 29, 29, 30] [59, 2, 59, 1] = true := by decide +kernel
  rw [show (√959 : ℝ) = √((959 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.terms_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_terms (m := 30) (Ps := [30, 29, 29, 30]) (Qs := [59, 2, 59, 1]) (f := A040928) (K := 5) (L := 4)
    rfl (by norm_num) (by norm_num) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A040928, A040928.P3484594305526774822.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 4 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A040928, A040928.P3484594305526774822.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
