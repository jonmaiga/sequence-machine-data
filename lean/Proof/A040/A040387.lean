import Prog.A040.A0403
import Proof.Lib.ContFrac

/-- A040387: Continued fraction for sqrt(408): its head, then its partial denominators. -/
theorem A040387.anchor (n : ℕ) :
    (A040387 n : ℝ) = if n = 0 then (GenContFract.of (√408 : ℝ)).h else ((GenContFract.of (√408 : ℝ)).partDens.get? (n - 1)).getD 0 := by
  have hv : SequenceProof.SqrtCF.valid 408 20 [20, 20] [8, 1] = true := by decide +kernel
  rw [show (√408 : ℝ) = √((408 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.terms_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_terms (m := 20) (Ps := [20, 20]) (Qs := [8, 1]) (f := A040387) (K := 3) (L := 2)
    rfl (by norm_num) (by norm_num) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A040387, A040387.P17366250078760701348.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 2 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A040387, A040387.P17366250078760701348.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
