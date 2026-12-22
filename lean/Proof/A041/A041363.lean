import Prog.A041.A0413
import Proof.Lib.ContFrac

/-- A041363: Denominators of continued fraction convergents to sqrt(195). -/
theorem A041363.anchor (n : ℕ) :
    (A041363 n : ℝ) = (GenContFract.of (√195 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 195 13 [13, 13] [26, 1] = true := by decide +kernel
  rw [show (√195 : ℝ) = √((195 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 13) (Ps := [13, 13]) (Qs := [26, 1]) (f := A041363) (u0 := 0) (u1 := 1)
    (s := 1) (K := 4) (L := 2) (L2 := 4) (t := 28) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041363, A041363.P1149795143717309265.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 2 < n by omega, show n - 4 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A041363, A041363.P1149795143717309265.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
