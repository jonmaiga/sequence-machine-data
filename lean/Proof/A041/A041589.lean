import Prog.A041.A0415
import Proof.Lib.ContFrac

/-- A041589: Denominators of continued fraction convergents to sqrt(312). -/
theorem A041589.anchor (n : ℕ) :
    (A041589 n : ℝ) = (GenContFract.of (√312 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 312 17 [17, 6, 6, 17] [23, 12, 23, 1] = true := by decide +kernel
  rw [show (√312 : ℝ) = √((312 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 17) (Ps := [17, 6, 6, 17]) (Qs := [23, 12, 23, 1]) (f := A041589) (u0 := 0) (u1 := 1)
    (s := 1) (K := 8) (L := 4) (L2 := 8) (t := 106) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041589, A041589.P14866040070306637471.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 4 < n by omega, show n - 8 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A041589, A041589.P14866040070306637471.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
