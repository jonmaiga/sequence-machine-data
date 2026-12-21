import Prog.A042.A0420
import Proof.Lib.ContFrac

/-- A042057: Denominators of continued fraction convergents to sqrt(552). -/
theorem A042057.anchor (n : ℕ) :
    (A042057 n : ℝ) = (GenContFract.of (√552 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 552 23 [23, 23] [23, 1] = true := by decide +kernel
  rw [show (√552 : ℝ) = √((552 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 23) (Ps := [23, 23]) (Qs := [23, 1]) (f := A042057) (u0 := 0) (u1 := 1)
    (s := 1) (K := 4) (L := 2) (L2 := 4) (t := 94) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A042057, A042057.P10314496583342700959.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 2 < n by omega, show n - 4 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A042057, A042057.P10314496583342700959.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
