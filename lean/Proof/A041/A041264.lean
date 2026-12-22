import Prog.A041.A0412
import Proof.Lib.ContFrac

/-- A041264: Numerators of continued fraction convergents to sqrt(145). -/
theorem A041264.anchor (n : ℕ) :
    (A041264 n : ℝ) = (GenContFract.of (√145 : ℝ)).nums n := by
  have hv : SequenceProof.SqrtCF.valid 145 12 [12] [1] = true := by decide +kernel
  rw [show (√145 : ℝ) = √((145 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.nums_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 12) (Ps := [12]) (Qs := [1]) (f := A041264) (u0 := 1) (u1 := 12)
    (s := 1) (K := 2) (L := 1) (L2 := 2) (t := 24) (d := -1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041264, A041264.P15008732142144828960.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 1 < n by omega, show n - 2 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A041264, A041264.P15008732142144828960.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
