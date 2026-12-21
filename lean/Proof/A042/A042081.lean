import Prog.A042.A0420
import Proof.Lib.ContFrac

/-- A042081: Denominators of continued fraction convergents to sqrt(564). -/
theorem A042081.anchor (n : ℕ) :
    (A042081 n : ℝ) = (GenContFract.of (√564 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 564 23 [23, 12, 12, 23] [35, 12, 35, 1] = true := by decide +kernel
  rw [show (√564 : ℝ) = √((564 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 23) (Ps := [23, 12, 12, 23]) (Qs := [35, 12, 35, 1]) (f := A042081) (u0 := 0) (u1 := 1)
    (s := 1) (K := 8) (L := 4) (L2 := 8) (t := 190) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A042081, A042081.P11255694292900634675.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 4 < n by omega, show n - 8 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A042081, A042081.P11255694292900634675.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
