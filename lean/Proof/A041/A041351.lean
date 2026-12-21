import Prog.A041.A0413
import Proof.Lib.ContFrac

/-- A041351: Denominators of continued fraction convergents to sqrt(189). -/
theorem A041351.anchor (n : ℕ) :
    (A041351 n : ℝ) = (GenContFract.of (√189 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 189 13 [13, 7, 7, 13] [20, 7, 20, 1] = true := by decide +kernel
  rw [show (√189 : ℝ) = √((189 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 13) (Ps := [13, 7, 7, 13]) (Qs := [20, 7, 20, 1]) (f := A041351) (u0 := 0) (u1 := 1)
    (s := 1) (K := 8) (L := 4) (L2 := 8) (t := 110) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041351, A041351.P2952019018534820385.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 4 < n by omega, show n - 8 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A041351, A041351.P2952019018534820385.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
