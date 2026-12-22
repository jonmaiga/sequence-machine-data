import Prog.A040.A0407
import Proof.Lib.ContFrac

/-- A040799: Continued fraction for sqrt(828): its head, then its partial denominators. -/
theorem A040799.anchor (n : ℕ) :
    (A040799 n : ℝ) = if n = 0 then (GenContFract.of (√828 : ℝ)).h else ((GenContFract.of (√828 : ℝ)).partDens.get? (n - 1)).getD 0 := by
  have hv : SequenceProof.SqrtCF.valid 828 28 [28, 16, 23, 23, 16, 28] [44, 13, 23, 13, 44, 1] = true := by decide +kernel
  rw [show (√828 : ℝ) = √((828 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.terms_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_terms (m := 28) (Ps := [28, 16, 23, 23, 16, 28]) (Qs := [44, 13, 23, 13, 44, 1]) (f := A040799) (K := 7) (L := 6)
    rfl (by norm_num) (by norm_num) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A040799, A040799.P4848548327283226473.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 6 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A040799, A040799.P4848548327283226473.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
