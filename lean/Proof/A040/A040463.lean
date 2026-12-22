import Prog.A040.A0404
import Proof.Lib.ContFrac

/-- A040463: Continued fraction for sqrt(486): its head, then its partial denominators. -/
theorem A040463.anchor (n : ℕ) :
    (A040463 n : ℝ) = if n = 0 then (GenContFract.of (√486 : ℝ)).h else ((GenContFract.of (√486 : ℝ)).partDens.get? (n - 1)).getD 0 := by
  have hv : SequenceProof.SqrtCF.valid 486 22 [22, 22] [2, 1] = true := by decide +kernel
  rw [show (√486 : ℝ) = √((486 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.terms_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_terms (m := 22) (Ps := [22, 22]) (Qs := [2, 1]) (f := A040463) (K := 3) (L := 2)
    rfl (by norm_num) (by norm_num) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A040463, A040463.P13616816130210762293.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 2 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A040463, A040463.P13616816130210762293.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
