import Prog.A010.A0101
import Proof.Lib.ContFrac

/-- A010121: Continued fraction for sqrt(7): its head, then its partial denominators. -/
theorem A010121.anchor (n : ℕ) :
    (A010121 n : ℝ) = if n = 0 then (GenContFract.of (√7 : ℝ)).h else ((GenContFract.of (√7 : ℝ)).partDens.get? (n - 1)).getD 0 := by
  have hv : SequenceProof.SqrtCF.valid 7 2 [2, 1, 1, 2] [3, 2, 3, 1] = true := by decide +kernel
  rw [show (√7 : ℝ) = √((7 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.terms_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_terms (m := 2) (Ps := [2, 1, 1, 2]) (Qs := [3, 2, 3, 1]) (f := A010121) (K := 5) (L := 4)
    rfl (by norm_num) (by norm_num) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A010121, A010121.P12688679297124374582.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 4 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A010121, A010121.P12688679297124374582.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
