import Prog.A041.A0411
import Proof.Lib.ContFrac

/-- A041161: Denominators of continued fraction convergents to sqrt(90). -/
theorem A041161.anchor (n : ℕ) :
    (A041161 n : ℝ) = (GenContFract.of (√90 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 90 9 [9, 9] [9, 1] = true := by decide +kernel
  rw [show (√90 : ℝ) = √((90 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 9) (Ps := [9, 9]) (Qs := [9, 1]) (f := A041161) (u0 := 0) (u1 := 1)
    (s := 1) (K := 4) (L := 2) (L2 := 4) (t := 38) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041161, A041161.P9967215436243591298.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 2 < n by omega, show n - 4 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A041161, A041161.P9967215436243591298.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
