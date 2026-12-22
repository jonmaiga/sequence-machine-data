import Prog.A041.A0411
import Proof.Lib.ContFrac

/-- A041112: Numerators of continued fraction convergents to sqrt(65). -/
theorem A041112.anchor (n : ℕ) :
    (A041112 n : ℝ) = (GenContFract.of (√65 : ℝ)).nums n := by
  have hv : SequenceProof.SqrtCF.valid 65 8 [8] [1] = true := by decide +kernel
  rw [show (√65 : ℝ) = √((65 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.nums_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 8) (Ps := [8]) (Qs := [1]) (f := A041112) (u0 := 1) (u1 := 8)
    (s := 1) (K := 2) (L := 1) (L2 := 2) (t := 16) (d := -1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041112, A041112.P7179192648694745073.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 1 < n by omega, show n - 2 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A041112, A041112.P7179192648694745073.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
