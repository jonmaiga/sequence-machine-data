import Prog.A040.A0403
import Proof.Lib.ContFrac

/-- A040317: Continued fraction for sqrt(336): its head, then its partial denominators. -/
theorem A040317.anchor (n : ℕ) :
    (A040317 n : ℝ) = if n = 0 then (GenContFract.of (√336 : ℝ)).h else ((GenContFract.of (√336 : ℝ)).partDens.get? (n - 1)).getD 0 := by
  have hv : SequenceProof.SqrtCF.valid 336 18 [18, 18] [12, 1] = true := by decide +kernel
  rw [show (√336 : ℝ) = √((336 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.terms_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_terms (m := 18) (Ps := [18, 18]) (Qs := [12, 1]) (f := A040317) (K := 3) (L := 2)
    rfl (by norm_num) (by norm_num) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A040317, A040317.P12919923740715466486.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 2 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A040317, A040317.P12919923740715466486.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
