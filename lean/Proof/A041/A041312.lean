import Prog.A041.A0413
import Proof.Lib.ContFrac

/-- A041312: Numerators of continued fraction convergents to sqrt(170). -/
theorem A041312.anchor (n : ℕ) :
    (A041312 n : ℝ) = (GenContFract.of (√170 : ℝ)).nums n := by
  have hv : SequenceProof.SqrtCF.valid 170 13 [13] [1] = true := by decide +kernel
  rw [show (√170 : ℝ) = √((170 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.nums_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 13) (Ps := [13]) (Qs := [1]) (f := A041312) (u0 := 1) (u1 := 13)
    (s := 1) (K := 2) (L := 1) (L2 := 2) (t := 26) (d := -1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041312, A041312.P15883561088714022904.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 1 < n by omega, show n - 2 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A041312, A041312.P15883561088714022904.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
