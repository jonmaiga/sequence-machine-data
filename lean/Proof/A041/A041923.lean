import Prog.A041.A0419
import Proof.Lib.ContFrac

/-- A041923: Denominators of continued fraction convergents to sqrt(483). -/
theorem A041923.anchor (n : ℕ) :
    (A041923 n : ℝ) = (GenContFract.of (√483 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 483 21 [21, 21] [42, 1] = true := by decide +kernel
  rw [show (√483 : ℝ) = √((483 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 21) (Ps := [21, 21]) (Qs := [42, 1]) (f := A041923) (u0 := 0) (u1 := 1)
    (s := 1) (K := 4) (L := 2) (L2 := 4) (t := 44) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041923, A041923.P13341697187303893232.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 2 < n by omega, show n - 4 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A041923, A041923.P13341697187303893232.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
