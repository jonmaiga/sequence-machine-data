import Prog.A041.A0419
import Proof.Lib.ContFrac

/-- A041967: Denominators of continued fraction convergents to sqrt(506). -/
theorem A041967.anchor (n : ℕ) :
    (A041967 n : ℝ) = (GenContFract.of (√506 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 506 22 [22, 22] [22, 1] = true := by decide +kernel
  rw [show (√506 : ℝ) = √((506 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 22) (Ps := [22, 22]) (Qs := [22, 1]) (f := A041967) (u0 := 0) (u1 := 1)
    (s := 1) (K := 4) (L := 2) (L2 := 4) (t := 90) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041967, A041967.P18374034172772300654.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 2 < n by omega, show n - 4 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A041967, A041967.P18374034172772300654.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
