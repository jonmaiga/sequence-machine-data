import Prog.A010.A0101
import Proof.Lib.ContFrac

/-- A010178: Continued fraction for sqrt(113): its head, then its partial denominators. -/
theorem A010178.anchor (n : ℕ) :
    (A010178 n : ℝ) = if n = 0 then (GenContFract.of (√113 : ℝ)).h else ((GenContFract.of (√113 : ℝ)).partDens.get? (n - 1)).getD 0 := by
  have hv : SequenceProof.SqrtCF.valid 113 10 [10, 3, 5, 6, 8, 6, 5, 3, 10] [13, 8, 11, 7, 7, 11, 8, 13, 1] = true := by decide +kernel
  rw [show (√113 : ℝ) = √((113 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.terms_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_terms (m := 10) (Ps := [10, 3, 5, 6, 8, 6, 5, 3, 10]) (Qs := [13, 8, 11, 7, 7, 11, 8, 13, 1]) (f := A010178) (K := 10) (L := 9)
    rfl (by norm_num) (by norm_num) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A010178, A010178.P5471039329127057163.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 9 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A010178, A010178.P5471039329127057163.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
