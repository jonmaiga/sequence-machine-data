import Prog.A042.A0420
import Proof.Lib.ContFrac

/-- A042011: Denominators of continued fraction convergents to sqrt(528). -/
theorem A042011.anchor (n : ℕ) :
    (A042011 n : ℝ) = (GenContFract.of (√528 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 528 22 [22, 22] [44, 1] = true := by decide +kernel
  rw [show (√528 : ℝ) = √((528 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 22) (Ps := [22, 22]) (Qs := [44, 1]) (f := A042011) (u0 := 0) (u1 := 1)
    (s := 1) (K := 4) (L := 2) (L2 := 4) (t := 46) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A042011, A042011.P5938054614525699218.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 2 < n by omega, show n - 4 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A042011, A042011.P5938054614525699218.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
