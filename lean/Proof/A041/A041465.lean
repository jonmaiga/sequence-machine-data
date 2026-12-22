import Prog.A041.A0414
import Proof.Lib.ContFrac

/-- A041465: Denominators of continued fraction convergents to sqrt(248). -/
theorem A041465.anchor (n : ℕ) :
    (A041465 n : ℝ) = (GenContFract.of (√248 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 248 15 [15, 8, 8, 15] [23, 8, 23, 1] = true := by decide +kernel
  rw [show (√248 : ℝ) = √((248 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 15) (Ps := [15, 8, 8, 15]) (Qs := [23, 8, 23, 1]) (f := A041465) (u0 := 0) (u1 := 1)
    (s := 1) (K := 8) (L := 4) (L2 := 8) (t := 126) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041465, A041465.P14264061000374031653.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 4 < n by omega, show n - 8 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A041465, A041465.P14264061000374031653.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
