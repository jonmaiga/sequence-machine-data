import Prog.A040.A0408
import Proof.Lib.ContFrac

/-- A040872: Continued fraction for sqrt(903): its head, then its partial denominators. -/
theorem A040872.anchor (n : ℕ) :
    (A040872 n : ℝ) = if n = 0 then (GenContFract.of (√903 : ℝ)).h else ((GenContFract.of (√903 : ℝ)).partDens.get? (n - 1)).getD 0 := by
  have hv : SequenceProof.SqrtCF.valid 903 30 [30, 30] [3, 1] = true := by decide +kernel
  rw [show (√903 : ℝ) = √((903 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.terms_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_terms (m := 30) (Ps := [30, 30]) (Qs := [3, 1]) (f := A040872) (K := 3) (L := 2)
    rfl (by norm_num) (by norm_num) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A040872, A040872.P2801160740799025352.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 2 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A040872, A040872.P2801160740799025352.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
