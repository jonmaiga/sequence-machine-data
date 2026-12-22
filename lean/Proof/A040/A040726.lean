import Prog.A040.A0407
import Proof.Lib.ContFrac

/-- A040726: Continued fraction for sqrt(754): its head, then its partial denominators. -/
theorem A040726.anchor (n : ℕ) :
    (A040726 n : ℝ) = if n = 0 then (GenContFract.of (√754 : ℝ)).h else ((GenContFract.of (√754 : ℝ)).partDens.get? (n - 1)).getD 0 := by
  have hv : SequenceProof.SqrtCF.valid 754 27 [27, 23, 22, 8, 15, 8, 22, 23, 27] [25, 9, 30, 23, 23, 30, 9, 25, 1] = true := by decide +kernel
  rw [show (√754 : ℝ) = √((754 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.terms_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_terms (m := 27) (Ps := [27, 23, 22, 8, 15, 8, 22, 23, 27]) (Qs := [25, 9, 30, 23, 23, 30, 9, 25, 1]) (f := A040726) (K := 10) (L := 9)
    rfl (by norm_num) (by norm_num) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A040726, A040726.P599056237116543134.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 9 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A040726, A040726.P599056237116543134.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
