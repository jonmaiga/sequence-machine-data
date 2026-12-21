import Prog.A040.A0403
import Proof.Lib.ContFrac

/-- A040341: Continued fraction for sqrt(360): its head, then its partial denominators. -/
theorem A040341.anchor (n : ℕ) :
    (A040341 n : ℝ) = if n = 0 then (GenContFract.of (√360 : ℝ)).h else ((GenContFract.of (√360 : ℝ)).partDens.get? (n - 1)).getD 0 := by
  have hv : SequenceProof.SqrtCF.valid 360 18 [18, 18] [36, 1] = true := by decide +kernel
  rw [show (√360 : ℝ) = √((360 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.terms_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_terms (m := 18) (Ps := [18, 18]) (Qs := [36, 1]) (f := A040341) (K := 3) (L := 2)
    rfl (by norm_num) (by norm_num) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A040341, A040341.P204286412123160672.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 2 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A040341, A040341.P204286412123160672.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
