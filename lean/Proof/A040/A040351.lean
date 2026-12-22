import Prog.A040.A0403
import Proof.Lib.ContFrac

/-- A040351: Continued fraction for sqrt(371): its head, then its partial denominators. -/
theorem A040351.anchor (n : ℕ) :
    (A040351 n : ℝ) = if n = 0 then (GenContFract.of (√371 : ℝ)).h else ((GenContFract.of (√371 : ℝ)).partDens.get? (n - 1)).getD 0 := by
  have hv : SequenceProof.SqrtCF.valid 371 19 [19, 11, 14, 14, 11, 19] [10, 25, 7, 25, 10, 1] = true := by decide +kernel
  rw [show (√371 : ℝ) = √((371 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.terms_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_terms (m := 19) (Ps := [19, 11, 14, 14, 11, 19]) (Qs := [10, 25, 7, 25, 10, 1]) (f := A040351) (K := 7) (L := 6)
    rfl (by norm_num) (by norm_num) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A040351, A040351.P5914724553776994039.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 6 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A040351, A040351.P5914724553776994039.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
