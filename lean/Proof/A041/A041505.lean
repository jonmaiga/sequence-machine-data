import Prog.A041.A0415
import Proof.Lib.ContFrac

/-- A041505: Denominators of continued fraction convergents to sqrt(269). -/
theorem A041505.anchor (n : ℕ) :
    (A041505 n : ℝ) = (GenContFract.of (√269 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 269 16 [16, 10, 16] [13, 13, 1] = true := by decide +kernel
  rw [show (√269 : ℝ) = √((269 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 16) (Ps := [16, 10, 16]) (Qs := [13, 13, 1]) (f := A041505) (u0 := 0) (u1 := 1)
    (s := 1) (K := 6) (L := 3) (L2 := 6) (t := 164) (d := -1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041505, A041505.P5522797116918286836.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 3 < n by omega, show n - 6 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A041505, A041505.P5522797116918286836.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
