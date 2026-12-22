import Prog.A041.A0410
import Proof.Lib.ContFrac

/-- A041058: Numerators of continued fraction convergents to sqrt(35). -/
theorem A041058.anchor (n : ℕ) :
    (A041058 n : ℝ) = (GenContFract.of (√35 : ℝ)).nums n := by
  have hv : SequenceProof.SqrtCF.valid 35 5 [5, 5] [10, 1] = true := by decide +kernel
  rw [show (√35 : ℝ) = √((35 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.nums_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 5) (Ps := [5, 5]) (Qs := [10, 1]) (f := A041058) (u0 := 1) (u1 := 5)
    (s := 1) (K := 4) (L := 2) (L2 := 4) (t := 12) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041058, A041058.P5739414859851063256.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 2 < n by omega, show n - 4 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A041058, A041058.P5739414859851063256.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
