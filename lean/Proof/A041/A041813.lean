import Prog.A041.A0418
import Proof.Lib.ContFrac

/-- A041813: Denominators of continued fraction convergents to sqrt(427). -/
theorem A041813.anchor (n : ℕ) :
    (A041813 n : ℝ) = (GenContFract.of (√427 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 427 20 [20, 7, 7, 20] [27, 14, 27, 1] = true := by decide +kernel
  rw [show (√427 : ℝ) = √((427 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 20) (Ps := [20, 7, 7, 20]) (Qs := [27, 14, 27, 1]) (f := A041813) (u0 := 0) (u1 := 1)
    (s := 1) (K := 8) (L := 4) (L2 := 8) (t := 124) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041813, A041813.P14285426618148577988.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 4 < n by omega, show n - 8 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A041813, A041813.P14285426618148577988.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
