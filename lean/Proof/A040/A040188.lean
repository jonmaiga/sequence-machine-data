import Prog.A040.A0401
import Proof.Lib.ContFrac

/-- A040188: Continued fraction for sqrt(203): its head, then its partial denominators. -/
theorem A040188.anchor (n : ℕ) :
    (A040188 n : ℝ) = if n = 0 then (GenContFract.of (√203 : ℝ)).h else ((GenContFract.of (√203 : ℝ)).partDens.get? (n - 1)).getD 0 := by
  have hv : SequenceProof.SqrtCF.valid 203 14 [14, 14] [7, 1] = true := by decide +kernel
  rw [show (√203 : ℝ) = √((203 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.terms_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_terms (m := 14) (Ps := [14, 14]) (Qs := [7, 1]) (f := A040188) (K := 3) (L := 2)
    rfl (by norm_num) (by norm_num) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A040188, A040188.P14319406205498971227.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 2 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A040188, A040188.P14319406205498971227.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
