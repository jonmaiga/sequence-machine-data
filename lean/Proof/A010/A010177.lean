import Prog.A010.A0101
import Proof.Lib.ContFrac

/-- A010177: Continued fraction for sqrt(112): its head, then its partial denominators. -/
theorem A010177.anchor (n : ℕ) :
    (A010177 n : ℝ) = if n = 0 then (GenContFract.of (√112 : ℝ)).h else ((GenContFract.of (√112 : ℝ)).partDens.get? (n - 1)).getD 0 := by
  have hv : SequenceProof.SqrtCF.valid 112 10 [10, 2, 7, 7, 2, 10] [12, 9, 7, 9, 12, 1] = true := by decide +kernel
  rw [show (√112 : ℝ) = √((112 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.terms_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_terms (m := 10) (Ps := [10, 2, 7, 7, 2, 10]) (Qs := [12, 9, 7, 9, 12, 1]) (f := A010177) (K := 7) (L := 6)
    rfl (by norm_num) (by norm_num) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A010177, A010177.P5098866238992721641.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 6 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A010177, A010177.P5098866238992721641.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
