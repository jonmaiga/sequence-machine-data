import Prog.A042.A0429
import Proof.Lib.ContFrac

/-- A042921: Denominators of continued fraction convergents to sqrt(992). -/
theorem A042921.anchor (n : ℕ) :
    (A042921 n : ℝ) = (GenContFract.of (√992 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 992 31 [31, 31] [31, 1] = true := by decide +kernel
  rw [show (√992 : ℝ) = √((992 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 31) (Ps := [31, 31]) (Qs := [31, 1]) (f := A042921) (u0 := 0) (u1 := 1)
    (s := 1) (K := 4) (L := 2) (L2 := 4) (t := 126) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A042921, A042921.P10480164338277351648.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 2 < n by omega, show n - 4 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A042921, A042921.P10480164338277351648.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
