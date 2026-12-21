import Prog.A041.A0411
import Proof.Lib.ContFrac

/-- A041144: Numerators of continued fraction convergents to sqrt(82). -/
theorem A041144.anchor (n : ℕ) :
    (A041144 n : ℝ) = (GenContFract.of (√82 : ℝ)).nums n := by
  have hv : SequenceProof.SqrtCF.valid 82 9 [9] [1] = true := by decide +kernel
  rw [show (√82 : ℝ) = √((82 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.nums_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 9) (Ps := [9]) (Qs := [1]) (f := A041144) (u0 := 1) (u1 := 9)
    (s := 1) (K := 2) (L := 1) (L2 := 2) (t := 18) (d := -1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041144, A041144.P15159387347847258268.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 1 < n by omega, show n - 2 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A041144, A041144.P15159387347847258268.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
