import Prog.A040.A0407
import Proof.Lib.ContFrac

/-- A040769: Continued fraction for sqrt(798): its head, then its partial denominators. -/
theorem A040769.anchor (n : ℕ) :
    (A040769 n : ℝ) = if n = 0 then (GenContFract.of (√798 : ℝ)).h else ((GenContFract.of (√798 : ℝ)).partDens.get? (n - 1)).getD 0 := by
  have hv : SequenceProof.SqrtCF.valid 798 28 [28, 28] [14, 1] = true := by decide +kernel
  rw [show (√798 : ℝ) = √((798 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.terms_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_terms (m := 28) (Ps := [28, 28]) (Qs := [14, 1]) (f := A040769) (K := 3) (L := 2)
    rfl (by norm_num) (by norm_num) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A040769, A040769.P1551329016444785163.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 2 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A040769, A040769.P1551329016444785163.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
