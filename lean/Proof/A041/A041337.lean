import Prog.A041.A0413
import Proof.Lib.ContFrac

/-- A041337: Denominators of continued fraction convergents to sqrt(182). -/
theorem A041337.anchor (n : ℕ) :
    (A041337 n : ℝ) = (GenContFract.of (√182 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 182 13 [13, 13] [13, 1] = true := by decide +kernel
  rw [show (√182 : ℝ) = √((182 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 13) (Ps := [13, 13]) (Qs := [13, 1]) (f := A041337) (u0 := 0) (u1 := 1)
    (s := 1) (K := 4) (L := 2) (L2 := 4) (t := 54) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041337, A041337.P13627468944054800501.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 2 < n by omega, show n - 4 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A041337, A041337.P13627468944054800501.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
