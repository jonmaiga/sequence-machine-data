import Prog.A042.A0421
import Proof.Lib.ContFrac

/-- A042135: Denominators of continued fraction convergents to sqrt(592). -/
theorem A042135.anchor (n : ℕ) :
    (A042135 n : ℝ) = (GenContFract.of (√592 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 592 24 [24, 24] [16, 1] = true := by decide +kernel
  rw [show (√592 : ℝ) = √((592 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 24) (Ps := [24, 24]) (Qs := [16, 1]) (f := A042135) (u0 := 0) (u1 := 1)
    (s := 1) (K := 4) (L := 2) (L2 := 4) (t := 146) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A042135, A042135.P10074391598035256981.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 2 < n by omega, show n - 4 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A042135, A042135.P10074391598035256981.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
