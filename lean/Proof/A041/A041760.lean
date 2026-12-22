import Prog.A041.A0417
import Proof.Lib.ContFrac

/-- A041760: Numerators of continued fraction convergents to sqrt(401). -/
theorem A041760.anchor (n : ℕ) :
    (A041760 n : ℝ) = (GenContFract.of (√401 : ℝ)).nums n := by
  have hv : SequenceProof.SqrtCF.valid 401 20 [20] [1] = true := by decide +kernel
  rw [show (√401 : ℝ) = √((401 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.nums_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 20) (Ps := [20]) (Qs := [1]) (f := A041760) (u0 := 1) (u1 := 20)
    (s := 1) (K := 2) (L := 1) (L2 := 2) (t := 40) (d := -1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041760, A041760.P10081993796438772787.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 1 < n by omega, show n - 2 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A041760, A041760.P10081993796438772787.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
