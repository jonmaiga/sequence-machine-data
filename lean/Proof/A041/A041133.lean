import Prog.A041.A0411
import Proof.Lib.ContFrac

/-- A041133: Denominators of continued fraction convergents to sqrt(75). -/
theorem A041133.anchor (n : ℕ) :
    (A041133 n : ℝ) = (GenContFract.of (√75 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 75 8 [8, 3, 3, 8] [11, 6, 11, 1] = true := by decide +kernel
  rw [show (√75 : ℝ) = √((75 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 8) (Ps := [8, 3, 3, 8]) (Qs := [11, 6, 11, 1]) (f := A041133) (u0 := 0) (u1 := 1)
    (s := 1) (K := 8) (L := 4) (L2 := 8) (t := 52) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041133, A041133.P5086742199320334834.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 4 < n by omega, show n - 8 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A041133, A041133.P5086742199320334834.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
