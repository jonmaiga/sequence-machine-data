import Prog.A041.A0418
import Proof.Lib.ContFrac

/-- A041838: Numerators of continued fraction convergents to sqrt(440). -/
theorem A041838.anchor (n : ℕ) :
    (A041838 n : ℝ) = (GenContFract.of (√440 : ℝ)).nums n := by
  have hv : SequenceProof.SqrtCF.valid 440 20 [20, 20] [40, 1] = true := by decide +kernel
  rw [show (√440 : ℝ) = √((440 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.nums_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 20) (Ps := [20, 20]) (Qs := [40, 1]) (f := A041838) (u0 := 1) (u1 := 20)
    (s := 1) (K := 4) (L := 2) (L2 := 4) (t := 42) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041838, A041838.P13543000929243583135.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 2 < n by omega, show n - 4 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A041838, A041838.P13543000929243583135.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
