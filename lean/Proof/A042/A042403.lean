import Prog.A042.A0424
import Proof.Lib.ContFrac

/-- A042403: Denominators of continued fraction convergents to sqrt(728). -/
theorem A042403.anchor (n : ℕ) :
    (A042403 n : ℝ) = (GenContFract.of (√728 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 728 26 [26, 26] [52, 1] = true := by decide +kernel
  rw [show (√728 : ℝ) = √((728 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 26) (Ps := [26, 26]) (Qs := [52, 1]) (f := A042403) (u0 := 0) (u1 := 1)
    (s := 1) (K := 4) (L := 2) (L2 := 4) (t := 54) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A042403, A042403.P309998127687783611.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 2 < n by omega, show n - 4 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A042403, A042403.P309998127687783611.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
