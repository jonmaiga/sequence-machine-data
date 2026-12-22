import Prog.A040.A0405
import Proof.Lib.ContFrac

/-- A040563: Continued fraction for sqrt(588): its head, then its partial denominators. -/
theorem A040563.anchor (n : ℕ) :
    (A040563 n : ℝ) = if n = 0 then (GenContFract.of (√588 : ℝ)).h else ((GenContFract.of (√588 : ℝ)).partDens.get? (n - 1)).getD 0 := by
  have hv : SequenceProof.SqrtCF.valid 588 24 [24, 24] [12, 1] = true := by decide +kernel
  rw [show (√588 : ℝ) = √((588 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.terms_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_terms (m := 24) (Ps := [24, 24]) (Qs := [12, 1]) (f := A040563) (K := 3) (L := 2)
    rfl (by norm_num) (by norm_num) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A040563, A040563.P11950361092149395501.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 2 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A040563, A040563.P11950361092149395501.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
