import Prog.A040.A0404
import Proof.Lib.ContFrac

/-- A040480: Continued fraction for sqrt(503): its head, then its partial denominators. -/
theorem A040480.anchor (n : ℕ) :
    (A040480 n : ℝ) = if n = 0 then (GenContFract.of (√503 : ℝ)).h else ((GenContFract.of (√503 : ℝ)).partDens.get? (n - 1)).getD 0 := by
  have hv : SequenceProof.SqrtCF.valid 503 22 [22, 16, 10, 21, 21, 10, 16, 22] [19, 13, 31, 2, 31, 13, 19, 1] = true := by decide +kernel
  rw [show (√503 : ℝ) = √((503 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.terms_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_terms (m := 22) (Ps := [22, 16, 10, 21, 21, 10, 16, 22]) (Qs := [19, 13, 31, 2, 31, 13, 19, 1]) (f := A040480) (K := 9) (L := 8)
    rfl (by norm_num) (by norm_num) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A040480, A040480.P15502341373887760822.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 8 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A040480, A040480.P15502341373887760822.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
