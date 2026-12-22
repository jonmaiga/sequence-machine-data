import Prog.A040.A0406
import Proof.Lib.ContFrac

/-- A040624: Continued fraction for sqrt(650): its head, then its partial denominators. -/
theorem A040624.anchor (n : ℕ) :
    (A040624 n : ℝ) = if n = 0 then (GenContFract.of (√650 : ℝ)).h else ((GenContFract.of (√650 : ℝ)).partDens.get? (n - 1)).getD 0 := by
  have hv : SequenceProof.SqrtCF.valid 650 25 [25, 25] [25, 1] = true := by decide +kernel
  rw [show (√650 : ℝ) = √((650 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.terms_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_terms (m := 25) (Ps := [25, 25]) (Qs := [25, 1]) (f := A040624) (K := 3) (L := 2)
    rfl (by norm_num) (by norm_num) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A040624, A040624.P10755281790934215631.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 2 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A040624, A040624.P10755281790934215631.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
