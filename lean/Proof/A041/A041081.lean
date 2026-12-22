import Prog.A041.A0410
import Proof.Lib.ContFrac

/-- A041081: Denominators of continued fraction convergents to sqrt(47). -/
theorem A041081.anchor (n : ℕ) :
    (A041081 n : ℝ) = (GenContFract.of (√47 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 47 6 [6, 5, 5, 6] [11, 2, 11, 1] = true := by decide +kernel
  rw [show (√47 : ℝ) = √((47 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 6) (Ps := [6, 5, 5, 6]) (Qs := [11, 2, 11, 1]) (f := A041081) (u0 := 0) (u1 := 1)
    (s := 1) (K := 8) (L := 4) (L2 := 8) (t := 96) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041081, A041081.P6621287335465192009.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 4 < n by omega, show n - 8 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A041081, A041081.P6621287335465192009.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
