import Prog.A001.A0010
import Proof.Lib.ContFrac

/-- A001077: Numerators of continued fraction convergents to sqrt(5), from the numerator 1 before the first convergent. -/
theorem A001077.anchor (n : ℕ) :
    (A001077 n : ℝ) = if n = 0 then 1 else (GenContFract.of (√5 : ℝ)).nums (n - 1) := by
  have hv : SequenceProof.SqrtCF.valid 5 2 [2] [1] = true := by decide +kernel
  rw [show (√5 : ℝ) = √((5 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.nums'_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 2) (Ps := [2]) (Qs := [1]) (f := A001077) (u0 := 1) (u1 := 2)
    (s := 0) (K := 2) (L := 1) (L2 := 2) (t := 4) (d := -1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A001077, A001077.P9735676340896861968.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 1 < n by omega, show n - 2 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A001077, A001077.P9735676340896861968.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
