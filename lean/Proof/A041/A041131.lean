import Prog.A041.A0411
import Proof.Lib.ContFrac

/-- A041131: Denominators of continued fraction convergents to sqrt(74). -/
theorem A041131.anchor (n : ℕ) :
    (A041131 n : ℝ) = (GenContFract.of (√74 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 74 8 [8, 2, 5, 2, 8] [10, 7, 7, 10, 1] = true := by decide +kernel
  rw [show (√74 : ℝ) = √((74 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 8) (Ps := [8, 2, 5, 2, 8]) (Qs := [10, 7, 7, 10, 1]) (f := A041131) (u0 := 0) (u1 := 1)
    (s := 1) (K := 10) (L := 5) (L2 := 10) (t := 86) (d := -1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041131, A041131.P5251432017907947157.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 5 < n by omega, show n - 10 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A041131, A041131.P5251432017907947157.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
