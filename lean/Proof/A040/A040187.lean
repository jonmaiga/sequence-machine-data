import Prog.A040.A0401
import Proof.Lib.ContFrac

/-- A040187: Continued fraction for sqrt(202): its head, then its partial denominators. -/
theorem A040187.anchor (n : ℕ) :
    (A040187 n : ℝ) = if n = 0 then (GenContFract.of (√202 : ℝ)).h else ((GenContFract.of (√202 : ℝ)).partDens.get? (n - 1)).getD 0 := by
  have hv : SequenceProof.SqrtCF.valid 202 14 [14, 10, 7, 11, 7, 10, 14] [6, 17, 9, 9, 17, 6, 1] = true := by decide +kernel
  rw [show (√202 : ℝ) = √((202 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.terms_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_terms (m := 14) (Ps := [14, 10, 7, 11, 7, 10, 14]) (Qs := [6, 17, 9, 9, 17, 6, 1]) (f := A040187) (K := 8) (L := 7)
    rfl (by norm_num) (by norm_num) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A040187, A040187.P16079794214572936351.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 7 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A040187, A040187.P16079794214572936351.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
