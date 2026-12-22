import Prog.A041.A0410
import Proof.Lib.ContFrac

/-- A041083: Denominators of continued fraction convergents to sqrt(48). -/
theorem A041083.anchor (n : ℕ) :
    (A041083 n : ℝ) = (GenContFract.of (√48 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 48 6 [6, 6] [12, 1] = true := by decide +kernel
  rw [show (√48 : ℝ) = √((48 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 6) (Ps := [6, 6]) (Qs := [12, 1]) (f := A041083) (u0 := 0) (u1 := 1)
    (s := 1) (K := 4) (L := 2) (L2 := 4) (t := 14) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041083, A041083.P14395245751364629949.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 2 < n by omega, show n - 4 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A041083, A041083.P14395245751364629949.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
