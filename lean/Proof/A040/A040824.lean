import Prog.A040.A0408
import Proof.Lib.ContFrac

/-- A040824: Continued fraction for sqrt(854): its head, then its partial denominators. -/
theorem A040824.anchor (n : ℕ) :
    (A040824 n : ℝ) = if n = 0 then (GenContFract.of (√854 : ℝ)).h else ((GenContFract.of (√854 : ℝ)).partDens.get? (n - 1)).getD 0 := by
  have hv : SequenceProof.SqrtCF.valid 854 29 [29, 23, 27, 28, 28, 27, 23, 29] [13, 25, 5, 14, 5, 25, 13, 1] = true := by decide +kernel
  rw [show (√854 : ℝ) = √((854 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.terms_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_terms (m := 29) (Ps := [29, 23, 27, 28, 28, 27, 23, 29]) (Qs := [13, 25, 5, 14, 5, 25, 13, 1]) (f := A040824) (K := 9) (L := 8)
    rfl (by norm_num) (by norm_num) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A040824, A040824.P17277010443060937915.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 8 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A040824, A040824.P17277010443060937915.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
