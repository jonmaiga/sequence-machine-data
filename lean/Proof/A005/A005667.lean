import Prog.A005.A0056
import Proof.Lib.ContFrac

/-- A005667: Numerators of continued fraction convergents to sqrt(10), from the numerator 1 before the first convergent. -/
theorem A005667.anchor (n : ℕ) :
    (A005667 n : ℝ) = if n = 0 then 1 else (GenContFract.of (√10 : ℝ)).nums (n - 1) := by
  have hv : SequenceProof.SqrtCF.valid 10 3 [3] [1] = true := by decide +kernel
  rw [show (√10 : ℝ) = √((10 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.nums'_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 3) (Ps := [3]) (Qs := [1]) (f := A005667) (u0 := 1) (u1 := 3)
    (s := 0) (K := 2) (L := 1) (L2 := 2) (t := 6) (d := -1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A005667, A005667.P11209746265413363693.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 1 < n by omega, show n - 2 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A005667, A005667.P11209746265413363693.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
