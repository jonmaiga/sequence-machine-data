import Prog.A041.A0415
import Proof.Lib.ContFrac

/-- A041543: Denominators of continued fraction convergents to sqrt(288). -/
theorem A041543.anchor (n : ℕ) :
    (A041543 n : ℝ) = (GenContFract.of (√288 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 288 16 [16, 16] [32, 1] = true := by decide +kernel
  rw [show (√288 : ℝ) = √((288 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 16) (Ps := [16, 16]) (Qs := [32, 1]) (f := A041543) (u0 := 0) (u1 := 1)
    (s := 1) (K := 4) (L := 2) (L2 := 4) (t := 34) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041543, A041543.P16764524027776922696.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 2 < n by omega, show n - 4 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A041543, A041543.P16764524027776922696.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
