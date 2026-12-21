import Prog.A040.A0406
import Proof.Lib.ContFrac

/-- A040601: Continued fraction for sqrt(627): its head, then its partial denominators. -/
theorem A040601.anchor (n : ℕ) :
    (A040601 n : ℝ) = if n = 0 then (GenContFract.of (√627 : ℝ)).h else ((GenContFract.of (√627 : ℝ)).partDens.get? (n - 1)).getD 0 := by
  have hv : SequenceProof.SqrtCF.valid 627 25 [25, 25] [2, 1] = true := by decide +kernel
  rw [show (√627 : ℝ) = √((627 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.terms_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_terms (m := 25) (Ps := [25, 25]) (Qs := [2, 1]) (f := A040601) (K := 3) (L := 2)
    rfl (by norm_num) (by norm_num) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A040601, A040601.P4222061474212669633.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 2 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A040601, A040601.P4222061474212669633.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
