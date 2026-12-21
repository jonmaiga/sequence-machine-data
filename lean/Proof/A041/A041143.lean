import Prog.A041.A0411
import Proof.Lib.ContFrac

/-- A041143: Denominators of continued fraction convergents to sqrt(80). -/
theorem A041143.anchor (n : ℕ) :
    (A041143 n : ℝ) = (GenContFract.of (√80 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 80 8 [8, 8] [16, 1] = true := by decide +kernel
  rw [show (√80 : ℝ) = √((80 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 8) (Ps := [8, 8]) (Qs := [16, 1]) (f := A041143) (u0 := 0) (u1 := 1)
    (s := 1) (K := 4) (L := 2) (L2 := 4) (t := 18) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041143, A041143.P9037026930062718726.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 2 < n by omega, show n - 4 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A041143, A041143.P9037026930062718726.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
