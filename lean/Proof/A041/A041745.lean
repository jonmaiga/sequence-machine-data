import Prog.A041.A0417
import Proof.Lib.ContFrac

/-- A041745: Denominators of continued fraction convergents to sqrt(392). -/
theorem A041745.anchor (n : ℕ) :
    (A041745 n : ℝ) = (GenContFract.of (√392 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 392 19 [19, 12, 12, 19] [31, 8, 31, 1] = true := by decide +kernel
  rw [show (√392 : ℝ) = √((392 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 19) (Ps := [19, 12, 12, 19]) (Qs := [31, 8, 31, 1]) (f := A041745) (u0 := 0) (u1 := 1)
    (s := 1) (K := 8) (L := 4) (L2 := 8) (t := 198) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041745, A041745.P8095770582301270811.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 4 < n by omega, show n - 8 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A041745, A041745.P8095770582301270811.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
