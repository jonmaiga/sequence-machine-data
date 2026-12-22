import Prog.A005.A0056
import Proof.Lib.ContFrac

/-- A005668: Denominators of continued fraction convergents to sqrt(10), from the denominator 0 before the first convergent. -/
theorem A005668.anchor (n : ℕ) :
    (A005668 n : ℝ) = if n = 0 then 0 else (GenContFract.of (√10 : ℝ)).dens (n - 1) := by
  have hv : SequenceProof.SqrtCF.valid 10 3 [3] [1] = true := by decide +kernel
  rw [show (√10 : ℝ) = √((10 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens'_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 3) (Ps := [3]) (Qs := [1]) (f := A005668) (u0 := 0) (u1 := 1)
    (s := 0) (K := 2) (L := 1) (L2 := 2) (t := 6) (d := -1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A005668, A005668.P16454621697673047627.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 1 < n by omega, show n - 2 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A005668, A005668.P16454621697673047627.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
