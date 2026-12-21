import Prog.A041.A0413
import Proof.Lib.ContFrac

/-- A041343: Denominators of continued fraction convergents to sqrt(185). -/
theorem A041343.anchor (n : ℕ) :
    (A041343 n : ℝ) = (GenContFract.of (√185 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 185 13 [13, 3, 8, 3, 13] [16, 11, 11, 16, 1] = true := by decide +kernel
  rw [show (√185 : ℝ) = √((185 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 13) (Ps := [13, 3, 8, 3, 13]) (Qs := [16, 11, 11, 16, 1]) (f := A041343) (u0 := 0) (u1 := 1)
    (s := 1) (K := 10) (L := 5) (L2 := 10) (t := 136) (d := -1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041343, A041343.P3958583122076330670.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 5 < n by omega, show n - 10 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A041343, A041343.P3958583122076330670.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
