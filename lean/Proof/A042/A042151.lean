import Prog.A042.A0421
import Proof.Lib.ContFrac

/-- A042151: Denominators of continued fraction convergents to sqrt(600). -/
theorem A042151.anchor (n : ℕ) :
    (A042151 n : ℝ) = (GenContFract.of (√600 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 600 24 [24, 24] [24, 1] = true := by decide +kernel
  rw [show (√600 : ℝ) = √((600 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 24) (Ps := [24, 24]) (Qs := [24, 1]) (f := A042151) (u0 := 0) (u1 := 1)
    (s := 1) (K := 4) (L := 2) (L2 := 4) (t := 98) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A042151, A042151.P8442895041224723279.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 2 < n by omega, show n - 4 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A042151, A042151.P8442895041224723279.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
