import Prog.A040.A0406
import Proof.Lib.ContFrac

/-- A040653: Continued fraction for sqrt(680): its head, then its partial denominators. -/
theorem A040653.anchor (n : ℕ) :
    (A040653 n : ℝ) = if n = 0 then (GenContFract.of (√680 : ℝ)).h else ((GenContFract.of (√680 : ℝ)).partDens.get? (n - 1)).getD 0 := by
  have hv : SequenceProof.SqrtCF.valid 680 26 [26, 26] [4, 1] = true := by decide +kernel
  rw [show (√680 : ℝ) = √((680 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.terms_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_terms (m := 26) (Ps := [26, 26]) (Qs := [4, 1]) (f := A040653) (K := 3) (L := 2)
    rfl (by norm_num) (by norm_num) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A040653, A040653.P15139044130667057716.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 2 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A040653, A040653.P15139044130667057716.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
