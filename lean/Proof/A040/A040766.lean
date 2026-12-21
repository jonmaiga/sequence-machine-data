import Prog.A040.A0407
import Proof.Lib.ContFrac

/-- A040766: Continued fraction for sqrt(795): its head, then its partial denominators. -/
theorem A040766.anchor (n : ℕ) :
    (A040766 n : ℝ) = if n = 0 then (GenContFract.of (√795 : ℝ)).h else ((GenContFract.of (√795 : ℝ)).partDens.get? (n - 1)).getD 0 := by
  have hv : SequenceProof.SqrtCF.valid 795 28 [28, 27, 27, 28] [11, 6, 11, 1] = true := by decide +kernel
  rw [show (√795 : ℝ) = √((795 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.terms_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_terms (m := 28) (Ps := [28, 27, 27, 28]) (Qs := [11, 6, 11, 1]) (f := A040766) (K := 5) (L := 4)
    rfl (by norm_num) (by norm_num) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A040766, A040766.P6164536257403532282.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 4 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A040766, A040766.P6164536257403532282.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
