import Prog.A041.A0412
import Proof.Lib.ContFrac

/-- A041262: Numerators of continued fraction convergents to sqrt(143). -/
theorem A041262.anchor (n : ℕ) :
    (A041262 n : ℝ) = (GenContFract.of (√143 : ℝ)).nums n := by
  have hv : SequenceProof.SqrtCF.valid 143 11 [11, 11] [22, 1] = true := by decide +kernel
  rw [show (√143 : ℝ) = √((143 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.nums_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 11) (Ps := [11, 11]) (Qs := [22, 1]) (f := A041262) (u0 := 1) (u1 := 11)
    (s := 1) (K := 4) (L := 2) (L2 := 4) (t := 24) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041262, A041262.P5676863224015797848.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 2 < n by omega, show n - 4 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A041262, A041262.P5676863224015797848.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
