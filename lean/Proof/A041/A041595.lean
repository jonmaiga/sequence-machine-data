import Prog.A041.A0415
import Proof.Lib.ContFrac

/-- A041595: Denominators of continued fraction convergents to sqrt(315). -/
theorem A041595.anchor (n : ℕ) :
    (A041595 n : ℝ) = (GenContFract.of (√315 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 315 17 [17, 9, 9, 17] [26, 9, 26, 1] = true := by decide +kernel
  rw [show (√315 : ℝ) = √((315 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 17) (Ps := [17, 9, 9, 17]) (Qs := [26, 9, 26, 1]) (f := A041595) (u0 := 0) (u1 := 1)
    (s := 1) (K := 8) (L := 4) (L2 := 8) (t := 142) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041595, A041595.P2806147427049675241.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 4 < n by omega, show n - 8 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A041595, A041595.P2806147427049675241.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
