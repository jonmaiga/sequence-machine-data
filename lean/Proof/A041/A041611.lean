import Prog.A041.A0416
import Proof.Lib.ContFrac

/-- A041611: Denominators of continued fraction convergents to sqrt(323). -/
theorem A041611.anchor (n : ℕ) :
    (A041611 n : ℝ) = (GenContFract.of (√323 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 323 17 [17, 17] [34, 1] = true := by decide +kernel
  rw [show (√323 : ℝ) = √((323 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 17) (Ps := [17, 17]) (Qs := [34, 1]) (f := A041611) (u0 := 0) (u1 := 1)
    (s := 1) (K := 4) (L := 2) (L2 := 4) (t := 36) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041611, A041611.P12058786132409492038.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 2 < n by omega, show n - 4 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A041611, A041611.P12058786132409492038.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
