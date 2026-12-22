import Prog.A041.A0416
import Proof.Lib.ContFrac

/-- A041635: Denominators of continued fraction convergents to sqrt(336). -/
theorem A041635.anchor (n : ℕ) :
    (A041635 n : ℝ) = (GenContFract.of (√336 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 336 18 [18, 18] [12, 1] = true := by decide +kernel
  rw [show (√336 : ℝ) = √((336 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 18) (Ps := [18, 18]) (Qs := [12, 1]) (f := A041635) (u0 := 0) (u1 := 1)
    (s := 1) (K := 4) (L := 2) (L2 := 4) (t := 110) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041635, A041635.P1327258254238999232.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 2 < n by omega, show n - 4 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A041635, A041635.P1327258254238999232.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
