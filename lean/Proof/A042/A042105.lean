import Prog.A042.A0421
import Proof.Lib.ContFrac

/-- A042105: Denominators of continued fraction convergents to sqrt(577). -/
theorem A042105.anchor (n : ℕ) :
    (A042105 n : ℝ) = (GenContFract.of (√577 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 577 24 [24] [1] = true := by decide +kernel
  rw [show (√577 : ℝ) = √((577 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 24) (Ps := [24]) (Qs := [1]) (f := A042105) (u0 := 0) (u1 := 1)
    (s := 1) (K := 2) (L := 1) (L2 := 2) (t := 48) (d := -1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A042105, A042105.P17037170167803502363.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 1 < n by omega, show n - 2 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A042105, A042105.P17037170167803502363.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
