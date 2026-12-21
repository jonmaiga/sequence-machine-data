import Prog.A041.A0410
import Proof.Lib.ContFrac

/-- A041097: Denominators of continued fraction convergents to sqrt(56). -/
theorem A041097.anchor (n : ℕ) :
    (A041097 n : ℝ) = (GenContFract.of (√56 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 56 7 [7, 7] [7, 1] = true := by decide +kernel
  rw [show (√56 : ℝ) = √((56 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 7) (Ps := [7, 7]) (Qs := [7, 1]) (f := A041097) (u0 := 0) (u1 := 1)
    (s := 1) (K := 4) (L := 2) (L2 := 4) (t := 30) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041097, A041097.P13276312548577984626.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 2 < n by omega, show n - 4 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A041097, A041097.P13276312548577984626.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
