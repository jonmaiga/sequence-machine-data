import Prog.A040.A0405
import Proof.Lib.ContFrac

/-- A040527: Continued fraction for sqrt(551): its head, then its partial denominators. -/
theorem A040527.anchor (n : ℕ) :
    (A040527 n : ℝ) = if n = 0 then (GenContFract.of (√551 : ℝ)).h else ((GenContFract.of (√551 : ℝ)).partDens.get? (n - 1)).getD 0 := by
  have hv : SequenceProof.SqrtCF.valid 551 23 [23, 21, 19, 19, 21, 23] [22, 5, 38, 5, 22, 1] = true := by decide +kernel
  rw [show (√551 : ℝ) = √((551 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.terms_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_terms (m := 23) (Ps := [23, 21, 19, 19, 21, 23]) (Qs := [22, 5, 38, 5, 22, 1]) (f := A040527) (K := 7) (L := 6)
    rfl (by norm_num) (by norm_num) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A040527, A040527.P15471420833029263265.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 6 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A040527, A040527.P15471420833029263265.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
