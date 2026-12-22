import Prog.A041.A0410
import Proof.Lib.ContFrac

/-- A041069: Denominators of continued fraction convergents to sqrt(41). -/
theorem A041069.anchor (n : ℕ) :
    (A041069 n : ℝ) = (GenContFract.of (√41 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 41 6 [6, 4, 6] [5, 5, 1] = true := by decide +kernel
  rw [show (√41 : ℝ) = √((41 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 6) (Ps := [6, 4, 6]) (Qs := [5, 5, 1]) (f := A041069) (u0 := 0) (u1 := 1)
    (s := 1) (K := 6) (L := 3) (L2 := 6) (t := 64) (d := -1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041069, A041069.P4475804458947785772.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 3 < n by omega, show n - 6 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A041069, A041069.P4475804458947785772.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
