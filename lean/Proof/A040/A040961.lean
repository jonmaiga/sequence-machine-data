import Prog.A040.A0409
import Proof.Lib.ContFrac

/-- A040961: Continued fraction for sqrt(993): its head, then its partial denominators. -/
theorem A040961.anchor (n : ℕ) :
    (A040961 n : ℝ) = if n = 0 then (GenContFract.of (√993 : ℝ)).h else ((GenContFract.of (√993 : ℝ)).partDens.get? (n - 1)).getD 0 := by
  have hv : SequenceProof.SqrtCF.valid 993 31 [31, 1, 30, 30, 1, 31] [32, 31, 3, 31, 32, 1] = true := by decide +kernel
  rw [show (√993 : ℝ) = √((993 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.terms_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_terms (m := 31) (Ps := [31, 1, 30, 30, 1, 31]) (Qs := [32, 31, 3, 31, 32, 1]) (f := A040961) (K := 7) (L := 6)
    rfl (by norm_num) (by norm_num) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A040961, A040961.P12239413092404773850.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 6 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A040961, A040961.P12239413092404773850.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
