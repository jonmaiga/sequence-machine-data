import Prog.A041.A0412
import Proof.Lib.ContFrac

/-- A041237: Denominators of continued fraction convergents to sqrt(130). -/
theorem A041237.anchor (n : ℕ) :
    (A041237 n : ℝ) = (GenContFract.of (√130 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 130 11 [11, 7, 11] [9, 9, 1] = true := by decide +kernel
  rw [show (√130 : ℝ) = √((130 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 11) (Ps := [11, 7, 11]) (Qs := [9, 9, 1]) (f := A041237) (u0 := 0) (u1 := 1)
    (s := 1) (K := 6) (L := 3) (L2 := 6) (t := 114) (d := -1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041237, A041237.P10328301136668872099.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 3 < n by omega, show n - 6 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A041237, A041237.P10328301136668872099.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
