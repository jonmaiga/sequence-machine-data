import Prog.A041.A0411
import Proof.Lib.ContFrac

/-- A041155: Denominators of continued fraction convergents to sqrt(87). -/
theorem A041155.anchor (n : ℕ) :
    (A041155 n : ℝ) = (GenContFract.of (√87 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 87 9 [9, 9] [6, 1] = true := by decide +kernel
  rw [show (√87 : ℝ) = √((87 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 9) (Ps := [9, 9]) (Qs := [6, 1]) (f := A041155) (u0 := 0) (u1 := 1)
    (s := 1) (K := 4) (L := 2) (L2 := 4) (t := 56) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041155, A041155.P4241069790150363583.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 2 < n by omega, show n - 4 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A041155, A041155.P4241069790150363583.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
