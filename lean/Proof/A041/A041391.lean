import Prog.A041.A0413
import Proof.Lib.ContFrac

/-- A041391: Denominators of continued fraction convergents to sqrt(210). -/
theorem A041391.anchor (n : ℕ) :
    (A041391 n : ℝ) = (GenContFract.of (√210 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 210 14 [14, 14] [14, 1] = true := by decide +kernel
  rw [show (√210 : ℝ) = √((210 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 14) (Ps := [14, 14]) (Qs := [14, 1]) (f := A041391) (u0 := 0) (u1 := 1)
    (s := 1) (K := 4) (L := 2) (L2 := 4) (t := 58) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041391, A041391.P10586969447159010185.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 2 < n by omega, show n - 4 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A041391, A041391.P10586969447159010185.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
