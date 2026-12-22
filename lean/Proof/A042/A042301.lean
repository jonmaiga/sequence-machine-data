import Prog.A042.A0423
import Proof.Lib.ContFrac

/-- A042301: Denominators of continued fraction convergents to sqrt(677). -/
theorem A042301.anchor (n : ℕ) :
    (A042301 n : ℝ) = (GenContFract.of (√677 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 677 26 [26] [1] = true := by decide +kernel
  rw [show (√677 : ℝ) = √((677 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 26) (Ps := [26]) (Qs := [1]) (f := A042301) (u0 := 0) (u1 := 1)
    (s := 1) (K := 2) (L := 1) (L2 := 2) (t := 52) (d := -1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A042301, A042301.P8330644888705433085.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 1 < n by omega, show n - 2 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A042301, A042301.P8330644888705433085.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
