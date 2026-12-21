import Prog.A041.A0412
import Proof.Lib.ContFrac

/-- A041257: Denominators of continued fraction convergents to sqrt(140). -/
theorem A041257.anchor (n : ℕ) :
    (A041257 n : ℝ) = (GenContFract.of (√140 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 140 11 [11, 8, 8, 11] [19, 4, 19, 1] = true := by decide +kernel
  rw [show (√140 : ℝ) = √((140 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 11) (Ps := [11, 8, 8, 11]) (Qs := [19, 4, 19, 1]) (f := A041257) (u0 := 0) (u1 := 1)
    (s := 1) (K := 8) (L := 4) (L2 := 8) (t := 142) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041257, A041257.P10780056327384786627.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 4 < n by omega, show n - 8 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A041257, A041257.P10780056327384786627.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
