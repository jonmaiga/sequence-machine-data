import Prog.A042.A0427
import Proof.Lib.ContFrac

/-- A042799: Denominators of continued fraction convergents to sqrt(930). -/
theorem A042799.anchor (n : ℕ) :
    (A042799 n : ℝ) = (GenContFract.of (√930 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 930 30 [30, 30] [30, 1] = true := by decide +kernel
  rw [show (√930 : ℝ) = √((930 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 30) (Ps := [30, 30]) (Qs := [30, 1]) (f := A042799) (u0 := 0) (u1 := 1)
    (s := 1) (K := 4) (L := 2) (L2 := 4) (t := 122) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A042799, A042799.P10197429628805452537.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 2 < n by omega, show n - 4 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A042799, A042799.P10197429628805452537.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
