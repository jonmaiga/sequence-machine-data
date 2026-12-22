import Prog.A041.A0411
import Proof.Lib.ContFrac

/-- A041173: Denominators of continued fraction convergents to sqrt(96). -/
theorem A041173.anchor (n : ℕ) :
    (A041173 n : ℝ) = (GenContFract.of (√96 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 96 9 [9, 6, 6, 9] [15, 4, 15, 1] = true := by decide +kernel
  rw [show (√96 : ℝ) = √((96 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 9) (Ps := [9, 6, 6, 9]) (Qs := [15, 4, 15, 1]) (f := A041173) (u0 := 0) (u1 := 1)
    (s := 1) (K := 8) (L := 4) (L2 := 8) (t := 98) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041173, A041173.P260030892562612781.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 4 < n by omega, show n - 8 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A041173, A041173.P260030892562612781.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
