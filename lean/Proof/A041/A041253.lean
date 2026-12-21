import Prog.A041.A0412
import Proof.Lib.ContFrac

/-- A041253: Denominators of continued fraction convergents to sqrt(138). -/
theorem A041253.anchor (n : ℕ) :
    (A041253 n : ℝ) = (GenContFract.of (√138 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 138 11 [11, 6, 6, 11] [17, 6, 17, 1] = true := by decide +kernel
  rw [show (√138 : ℝ) = √((138 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 11) (Ps := [11, 6, 6, 11]) (Qs := [17, 6, 17, 1]) (f := A041253) (u0 := 0) (u1 := 1)
    (s := 1) (K := 8) (L := 4) (L2 := 8) (t := 94) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041253, A041253.P2493662563062590019.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 4 < n by omega, show n - 8 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A041253, A041253.P2493662563062590019.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
