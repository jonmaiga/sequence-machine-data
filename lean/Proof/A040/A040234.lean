import Prog.A040.A0402
import Proof.Lib.ContFrac

/-- A040234: Continued fraction for sqrt(250): its head, then its partial denominators. -/
theorem A040234.anchor (n : ℕ) :
    (A040234 n : ℝ) = if n = 0 then (GenContFract.of (√250 : ℝ)).h else ((GenContFract.of (√250 : ℝ)).partDens.get? (n - 1)).getD 0 := by
  have hv : SequenceProof.SqrtCF.valid 250 15 [15, 10, 14, 13, 14, 10, 15] [25, 6, 9, 9, 6, 25, 1] = true := by decide +kernel
  rw [show (√250 : ℝ) = √((250 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.terms_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_terms (m := 15) (Ps := [15, 10, 14, 13, 14, 10, 15]) (Qs := [25, 6, 9, 9, 6, 25, 1]) (f := A040234) (K := 8) (L := 7)
    rfl (by norm_num) (by norm_num) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A040234, A040234.P15410506243904345858.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 7 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A040234, A040234.P15410506243904345858.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
