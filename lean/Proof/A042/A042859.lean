import Prog.A042.A0428
import Proof.Lib.ContFrac

/-- A042859: Denominators of continued fraction convergents to sqrt(960). -/
theorem A042859.anchor (n : ℕ) :
    (A042859 n : ℝ) = (GenContFract.of (√960 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 960 30 [30, 30] [60, 1] = true := by decide +kernel
  rw [show (√960 : ℝ) = √((960 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 30) (Ps := [30, 30]) (Qs := [60, 1]) (f := A042859) (u0 := 0) (u1 := 1)
    (s := 1) (K := 4) (L := 2) (L2 := 4) (t := 62) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A042859, A042859.P17928880354735713203.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 2 < n by omega, show n - 4 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A042859, A042859.P17928880354735713203.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
