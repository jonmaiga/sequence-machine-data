import Prog.A040.A0407
import Proof.Lib.ContFrac

/-- A040783: Continued fraction for sqrt(812): its head, then its partial denominators. -/
theorem A040783.anchor (n : ℕ) :
    (A040783 n : ℝ) = if n = 0 then (GenContFract.of (√812 : ℝ)).h else ((GenContFract.of (√812 : ℝ)).partDens.get? (n - 1)).getD 0 := by
  have hv : SequenceProof.SqrtCF.valid 812 28 [28, 28] [28, 1] = true := by decide +kernel
  rw [show (√812 : ℝ) = √((812 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.terms_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_terms (m := 28) (Ps := [28, 28]) (Qs := [28, 1]) (f := A040783) (K := 3) (L := 2)
    rfl (by norm_num) (by norm_num) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A040783, A040783.P11089680977228908855.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 2 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A040783, A040783.P11089680977228908855.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
