import Prog.A041.A0415
import Proof.Lib.ContFrac

/-- A041511: Denominators of continued fraction convergents to sqrt(272). -/
theorem A041511.anchor (n : ℕ) :
    (A041511 n : ℝ) = (GenContFract.of (√272 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 272 16 [16, 16] [16, 1] = true := by decide +kernel
  rw [show (√272 : ℝ) = √((272 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 16) (Ps := [16, 16]) (Qs := [16, 1]) (f := A041511) (u0 := 0) (u1 := 1)
    (s := 1) (K := 4) (L := 2) (L2 := 4) (t := 66) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041511, A041511.P6997673176157051633.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 2 < n by omega, show n - 4 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A041511, A041511.P6997673176157051633.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
