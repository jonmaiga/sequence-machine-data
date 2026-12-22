import Prog.A010.A0101
import Proof.Lib.ContFrac

/-- A010169: Continued fraction for sqrt(98): its head, then its partial denominators. -/
theorem A010169.anchor (n : ℕ) :
    (A010169 n : ℝ) = if n = 0 then (GenContFract.of (√98 : ℝ)).h else ((GenContFract.of (√98 : ℝ)).partDens.get? (n - 1)).getD 0 := by
  have hv : SequenceProof.SqrtCF.valid 98 9 [9, 8, 8, 9] [17, 2, 17, 1] = true := by decide +kernel
  rw [show (√98 : ℝ) = √((98 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.terms_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_terms (m := 9) (Ps := [9, 8, 8, 9]) (Qs := [17, 2, 17, 1]) (f := A010169) (K := 5) (L := 4)
    rfl (by norm_num) (by norm_num) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A010169, A010169.P2113618535921421123.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 4 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A010169, A010169.P2113618535921421123.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
