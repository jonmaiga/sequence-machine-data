import Prog.A041.A0414
import Proof.Lib.ContFrac

/-- A041421: Denominators of continued fraction convergents to sqrt(226). -/
theorem A041421.anchor (n : ℕ) :
    (A041421 n : ℝ) = (GenContFract.of (√226 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 226 15 [15] [1] = true := by decide +kernel
  rw [show (√226 : ℝ) = √((226 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 15) (Ps := [15]) (Qs := [1]) (f := A041421) (u0 := 0) (u1 := 1)
    (s := 1) (K := 2) (L := 1) (L2 := 2) (t := 30) (d := -1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041421, A041421.P13879902579617995261.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 1 < n by omega, show n - 2 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A041421, A041421.P13879902579617995261.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
