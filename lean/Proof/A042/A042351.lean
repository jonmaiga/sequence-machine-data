import Prog.A042.A0423
import Proof.Lib.ContFrac

/-- A042351: Denominators of continued fraction convergents to sqrt(702). -/
theorem A042351.anchor (n : ℕ) :
    (A042351 n : ℝ) = (GenContFract.of (√702 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 702 26 [26, 26] [26, 1] = true := by decide +kernel
  rw [show (√702 : ℝ) = √((702 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 26) (Ps := [26, 26]) (Qs := [26, 1]) (f := A042351) (u0 := 0) (u1 := 1)
    (s := 1) (K := 4) (L := 2) (L2 := 4) (t := 106) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A042351, A042351.P9477665814424271680.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 2 < n by omega, show n - 4 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A042351, A042351.P9477665814424271680.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
