import Prog.A042.A0427
import Proof.Lib.ContFrac

/-- A042779: Denominators of continued fraction convergents to sqrt(920). -/
theorem A042779.anchor (n : ℕ) :
    (A042779 n : ℝ) = (GenContFract.of (√920 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 920 30 [30, 30] [20, 1] = true := by decide +kernel
  rw [show (√920 : ℝ) = √((920 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 30) (Ps := [30, 30]) (Qs := [20, 1]) (f := A042779) (u0 := 0) (u1 := 1)
    (s := 1) (K := 4) (L := 2) (L2 := 4) (t := 182) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A042779, A042779.P12234492336992913476.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 2 < n by omega, show n - 4 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A042779, A042779.P12234492336992913476.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
