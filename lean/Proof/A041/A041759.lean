import Prog.A041.A0417
import Proof.Lib.ContFrac

/-- A041759: Denominators of continued fraction convergents to sqrt(399). -/
theorem A041759.anchor (n : ℕ) :
    (A041759 n : ℝ) = (GenContFract.of (√399 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 399 19 [19, 19] [38, 1] = true := by decide +kernel
  rw [show (√399 : ℝ) = √((399 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 19) (Ps := [19, 19]) (Qs := [38, 1]) (f := A041759) (u0 := 0) (u1 := 1)
    (s := 1) (K := 4) (L := 2) (L2 := 4) (t := 40) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041759, A041759.P13973142953696513817.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 2 < n by omega, show n - 4 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A041759, A041759.P13973142953696513817.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
