import Prog.A042.A0424
import Proof.Lib.ContFrac

/-- A042405: Denominators of continued fraction convergents to sqrt(730). -/
theorem A042405.anchor (n : ℕ) :
    (A042405 n : ℝ) = (GenContFract.of (√730 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 730 27 [27] [1] = true := by decide +kernel
  rw [show (√730 : ℝ) = √((730 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 27) (Ps := [27]) (Qs := [1]) (f := A042405) (u0 := 0) (u1 := 1)
    (s := 1) (K := 2) (L := 1) (L2 := 2) (t := 54) (d := -1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A042405, A042405.P6878399625632336921.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 1 < n by omega, show n - 2 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A042405, A042405.P6878399625632336921.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
