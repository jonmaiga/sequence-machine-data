import Prog.A042.A0426
import Proof.Lib.ContFrac

/-- A042625: Denominators of continued fraction convergents to sqrt(842). -/
theorem A042625.anchor (n : ℕ) :
    (A042625 n : ℝ) = (GenContFract.of (√842 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 842 29 [29] [1] = true := by decide +kernel
  rw [show (√842 : ℝ) = √((842 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 29) (Ps := [29]) (Qs := [1]) (f := A042625) (u0 := 0) (u1 := 1)
    (s := 1) (K := 2) (L := 1) (L2 := 2) (t := 58) (d := -1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A042625, A042625.P5308660141614182645.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 1 < n by omega, show n - 2 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A042625, A042625.P5308660141614182645.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
