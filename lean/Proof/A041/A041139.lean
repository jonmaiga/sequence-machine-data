import Prog.A041.A0411
import Proof.Lib.ContFrac

/-- A041139: Denominators of continued fraction convergents to sqrt(78). -/
theorem A041139.anchor (n : ℕ) :
    (A041139 n : ℝ) = (GenContFract.of (√78 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 78 8 [8, 6, 6, 8] [14, 3, 14, 1] = true := by decide +kernel
  rw [show (√78 : ℝ) = √((78 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 8) (Ps := [8, 6, 6, 8]) (Qs := [14, 3, 14, 1]) (f := A041139) (u0 := 0) (u1 := 1)
    (s := 1) (K := 8) (L := 4) (L2 := 8) (t := 106) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041139, A041139.P1183526581158809571.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 4 < n by omega, show n - 8 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A041139, A041139.P1183526581158809571.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
