import Prog.A010.A0101
import Proof.Lib.ContFrac

/-- A010133: Continued fraction for sqrt(41): its head, then its partial denominators. -/
theorem A010133.anchor (n : ℕ) :
    (A010133 n : ℝ) = if n = 0 then (GenContFract.of (√41 : ℝ)).h else ((GenContFract.of (√41 : ℝ)).partDens.get? (n - 1)).getD 0 := by
  have hv : SequenceProof.SqrtCF.valid 41 6 [6, 4, 6] [5, 5, 1] = true := by decide +kernel
  rw [show (√41 : ℝ) = √((41 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.terms_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_terms (m := 6) (Ps := [6, 4, 6]) (Qs := [5, 5, 1]) (f := A010133) (K := 4) (L := 3)
    rfl (by norm_num) (by norm_num) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A010133, A010133.P15074458958957198385.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 3 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A010133, A010133.P15074458958957198385.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
