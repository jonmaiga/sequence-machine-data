import Prog.A040.A0402
import Proof.Lib.ContFrac

/-- A040215: Continued fraction for sqrt(231): its head, then its partial denominators. -/
theorem A040215.anchor (n : ℕ) :
    (A040215 n : ℝ) = if n = 0 then (GenContFract.of (√231 : ℝ)).h else ((GenContFract.of (√231 : ℝ)).partDens.get? (n - 1)).getD 0 := by
  have hv : SequenceProof.SqrtCF.valid 231 15 [15, 15] [6, 1] = true := by decide +kernel
  rw [show (√231 : ℝ) = √((231 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.terms_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_terms (m := 15) (Ps := [15, 15]) (Qs := [6, 1]) (f := A040215) (K := 3) (L := 2)
    rfl (by norm_num) (by norm_num) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A040215, A040215.P11104022738662318493.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 2 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A040215, A040215.P11104022738662318493.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
