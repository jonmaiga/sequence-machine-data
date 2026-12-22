import Prog.A041.A0414
import Proof.Lib.ContFrac

/-- A041401: Denominators of continued fraction convergents to sqrt(215). -/
theorem A041401.anchor (n : ℕ) :
    (A041401 n : ℝ) = (GenContFract.of (√215 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 215 14 [14, 5, 5, 14] [19, 10, 19, 1] = true := by decide +kernel
  rw [show (√215 : ℝ) = √((215 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 14) (Ps := [14, 5, 5, 14]) (Qs := [19, 10, 19, 1]) (f := A041401) (u0 := 0) (u1 := 1)
    (s := 1) (K := 8) (L := 4) (L2 := 8) (t := 88) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041401, A041401.P17432966003171759748.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 4 < n by omega, show n - 8 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A041401, A041401.P17432966003171759748.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
