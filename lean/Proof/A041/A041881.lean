import Prog.A041.A0418
import Proof.Lib.ContFrac

/-- A041881: Denominators of continued fraction convergents to sqrt(462). -/
theorem A041881.anchor (n : ℕ) :
    (A041881 n : ℝ) = (GenContFract.of (√462 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 462 21 [21, 21] [21, 1] = true := by decide +kernel
  rw [show (√462 : ℝ) = √((462 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 21) (Ps := [21, 21]) (Qs := [21, 1]) (f := A041881) (u0 := 0) (u1 := 1)
    (s := 1) (K := 4) (L := 2) (L2 := 4) (t := 86) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041881, A041881.P3494221726450464264.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 2 < n by omega, show n - 4 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A041881, A041881.P3494221726450464264.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
