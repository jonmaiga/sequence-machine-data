import Prog.A041.A0410
import Proof.Lib.ContFrac

/-- A041060: Numerators of continued fraction convergents to sqrt(37). -/
theorem A041060.anchor (n : ℕ) :
    (A041060 n : ℝ) = (GenContFract.of (√37 : ℝ)).nums n := by
  have hv : SequenceProof.SqrtCF.valid 37 6 [6] [1] = true := by decide +kernel
  rw [show (√37 : ℝ) = √((37 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.nums_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 6) (Ps := [6]) (Qs := [1]) (f := A041060) (u0 := 1) (u1 := 6)
    (s := 1) (K := 2) (L := 1) (L2 := 2) (t := 12) (d := -1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041060, A041060.P17135726797736334604.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 1 < n by omega, show n - 2 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A041060, A041060.P17135726797736334604.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
