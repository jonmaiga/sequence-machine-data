import Prog.A041.A0410
import Proof.Lib.ContFrac

/-- A041087: Denominators of continued fraction convergents to sqrt(51). -/
theorem A041087.anchor (n : ℕ) :
    (A041087 n : ℝ) = (GenContFract.of (√51 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 51 7 [7, 7] [2, 1] = true := by decide +kernel
  rw [show (√51 : ℝ) = √((51 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 7) (Ps := [7, 7]) (Qs := [2, 1]) (f := A041087) (u0 := 0) (u1 := 1)
    (s := 1) (K := 4) (L := 2) (L2 := 4) (t := 100) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041087, A041087.P11831749048113918695.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 2 < n by omega, show n - 4 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A041087, A041087.P11831749048113918695.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
