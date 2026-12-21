import Prog.A040.A0406
import Proof.Lib.ContFrac

/-- A040603: Continued fraction for sqrt(629): its head, then its partial denominators. -/
theorem A040603.anchor (n : ℕ) :
    (A040603 n : ℝ) = if n = 0 then (GenContFract.of (√629 : ℝ)).h else ((GenContFract.of (√629 : ℝ)).partDens.get? (n - 1)).getD 0 := by
  have hv : SequenceProof.SqrtCF.valid 629 25 [25, 23, 2, 23, 25] [4, 25, 25, 4, 1] = true := by decide +kernel
  rw [show (√629 : ℝ) = √((629 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.terms_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_terms (m := 25) (Ps := [25, 23, 2, 23, 25]) (Qs := [4, 25, 25, 4, 1]) (f := A040603) (K := 6) (L := 5)
    rfl (by norm_num) (by norm_num) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A040603, A040603.P5282703412746088349.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 5 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A040603, A040603.P5282703412746088349.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
