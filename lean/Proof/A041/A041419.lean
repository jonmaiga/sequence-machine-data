import Prog.A041.A0414
import Proof.Lib.ContFrac

/-- A041419: Denominators of continued fraction convergents to sqrt(224). -/
theorem A041419.anchor (n : ℕ) :
    (A041419 n : ℝ) = (GenContFract.of (√224 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 224 14 [14, 14] [28, 1] = true := by decide +kernel
  rw [show (√224 : ℝ) = √((224 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 14) (Ps := [14, 14]) (Qs := [28, 1]) (f := A041419) (u0 := 0) (u1 := 1)
    (s := 1) (K := 4) (L := 2) (L2 := 4) (t := 30) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041419, A041419.P3900832587034244933.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 2 < n by omega, show n - 4 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A041419, A041419.P3900832587034244933.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
