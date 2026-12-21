import Prog.A042.A0420
import Proof.Lib.ContFrac

/-- A042013: Denominators of continued fraction convergents to sqrt(530). -/
theorem A042013.anchor (n : ℕ) :
    (A042013 n : ℝ) = (GenContFract.of (√530 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 530 23 [23] [1] = true := by decide +kernel
  rw [show (√530 : ℝ) = √((530 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 23) (Ps := [23]) (Qs := [1]) (f := A042013) (u0 := 0) (u1 := 1)
    (s := 1) (K := 2) (L := 1) (L2 := 2) (t := 46) (d := -1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A042013, A042013.P12544524084972164989.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 1 < n by omega, show n - 2 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A042013, A042013.P12544524084972164989.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
