import Prog.A041.A0414
import Proof.Lib.ContFrac

/-- A041431: Denominators of continued fraction convergents to sqrt(231). -/
theorem A041431.anchor (n : ℕ) :
    (A041431 n : ℝ) = (GenContFract.of (√231 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 231 15 [15, 15] [6, 1] = true := by decide +kernel
  rw [show (√231 : ℝ) = √((231 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 15) (Ps := [15, 15]) (Qs := [6, 1]) (f := A041431) (u0 := 0) (u1 := 1)
    (s := 1) (K := 4) (L := 2) (L2 := 4) (t := 152) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041431, A041431.P2027833437948310289.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 2 < n by omega, show n - 4 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A041431, A041431.P2027833437948310289.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
