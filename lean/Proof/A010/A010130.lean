import Prog.A010.A0101
import Proof.Lib.ContFrac

/-- A010130: Continued fraction for sqrt(32): its head, then its partial denominators. -/
theorem A010130.anchor (n : ℕ) :
    (A010130 n : ℝ) = if n = 0 then (GenContFract.of (√32 : ℝ)).h else ((GenContFract.of (√32 : ℝ)).partDens.get? (n - 1)).getD 0 := by
  have hv : SequenceProof.SqrtCF.valid 32 5 [5, 2, 2, 5] [7, 4, 7, 1] = true := by decide +kernel
  rw [show (√32 : ℝ) = √((32 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.terms_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_terms (m := 5) (Ps := [5, 2, 2, 5]) (Qs := [7, 4, 7, 1]) (f := A010130) (K := 5) (L := 4)
    rfl (by norm_num) (by norm_num) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A010130, A010130.P7820866009950932757.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 4 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A010130, A010130.P7820866009950932757.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
