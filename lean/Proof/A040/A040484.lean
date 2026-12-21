import Prog.A040.A0404
import Proof.Lib.ContFrac

/-- A040484: Continued fraction for sqrt(507): its head, then its partial denominators. -/
theorem A040484.anchor (n : ℕ) :
    (A040484 n : ℝ) = if n = 0 then (GenContFract.of (√507 : ℝ)).h else ((GenContFract.of (√507 : ℝ)).partDens.get? (n - 1)).getD 0 := by
  have hv : SequenceProof.SqrtCF.valid 507 22 [22, 1, 21, 21, 1, 22] [23, 22, 3, 22, 23, 1] = true := by decide +kernel
  rw [show (√507 : ℝ) = √((507 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.terms_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_terms (m := 22) (Ps := [22, 1, 21, 21, 1, 22]) (Qs := [23, 22, 3, 22, 23, 1]) (f := A040484) (K := 7) (L := 6)
    rfl (by norm_num) (by norm_num) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A040484, A040484.P9077195719069322114.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 6 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A040484, A040484.P9077195719069322114.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
