import Prog.A042.A0426
import Proof.Lib.ContFrac

/-- A042681: Denominators of continued fraction convergents to sqrt(870). -/
theorem A042681.anchor (n : ℕ) :
    (A042681 n : ℝ) = (GenContFract.of (√870 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 870 29 [29, 29] [29, 1] = true := by decide +kernel
  rw [show (√870 : ℝ) = √((870 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 29) (Ps := [29, 29]) (Qs := [29, 1]) (f := A042681) (u0 := 0) (u1 := 1)
    (s := 1) (K := 4) (L := 2) (L2 := 4) (t := 118) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A042681, A042681.P17189706849187608597.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 2 < n by omega, show n - 4 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A042681, A042681.P17189706849187608597.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
