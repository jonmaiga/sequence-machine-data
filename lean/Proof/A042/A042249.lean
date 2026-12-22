import Prog.A042.A0422
import Proof.Lib.ContFrac

/-- A042249: Denominators of continued fraction convergents to sqrt(650). -/
theorem A042249.anchor (n : ℕ) :
    (A042249 n : ℝ) = (GenContFract.of (√650 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 650 25 [25, 25] [25, 1] = true := by decide +kernel
  rw [show (√650 : ℝ) = √((650 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 25) (Ps := [25, 25]) (Qs := [25, 1]) (f := A042249) (u0 := 0) (u1 := 1)
    (s := 1) (K := 4) (L := 2) (L2 := 4) (t := 102) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A042249, A042249.P11205344450646246908.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 2 < n by omega, show n - 4 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A042249, A042249.P11205344450646246908.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
