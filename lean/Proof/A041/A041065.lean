import Prog.A041.A0410
import Proof.Lib.ContFrac

/-- A041065: Denominators of continued fraction convergents to sqrt(39). -/
theorem A041065.anchor (n : ℕ) :
    (A041065 n : ℝ) = (GenContFract.of (√39 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 39 6 [6, 6] [3, 1] = true := by decide +kernel
  rw [show (√39 : ℝ) = √((39 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 6) (Ps := [6, 6]) (Qs := [3, 1]) (f := A041065) (u0 := 0) (u1 := 1)
    (s := 1) (K := 4) (L := 2) (L2 := 4) (t := 50) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041065, A041065.P13304649898035522845.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 2 < n by omega, show n - 4 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A041065, A041065.P13304649898035522845.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
