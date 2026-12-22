import Prog.A042.A0422
import Proof.Lib.ContFrac

/-- A042275: Denominators of continued fraction convergents to sqrt(663). -/
theorem A042275.anchor (n : ℕ) :
    (A042275 n : ℝ) = (GenContFract.of (√663 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 663 25 [25, 13, 13, 25] [38, 13, 38, 1] = true := by decide +kernel
  rw [show (√663 : ℝ) = √((663 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 25) (Ps := [25, 13, 13, 25]) (Qs := [38, 13, 38, 1]) (f := A042275) (u0 := 0) (u1 := 1)
    (s := 1) (K := 8) (L := 4) (L2 := 8) (t := 206) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A042275, A042275.P1030660677313211527.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 4 < n by omega, show n - 8 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A042275, A042275.P1030660677313211527.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
