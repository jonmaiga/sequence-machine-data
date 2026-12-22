import Prog.A041.A0410
import Proof.Lib.ContFrac

/-- A041020: Numerators of continued fraction convergents to sqrt(14). -/
theorem A041020.anchor (n : ℕ) :
    (A041020 n : ℝ) = (GenContFract.of (√14 : ℝ)).nums n := by
  have hv : SequenceProof.SqrtCF.valid 14 3 [3, 2, 2, 3] [5, 2, 5, 1] = true := by decide +kernel
  rw [show (√14 : ℝ) = √((14 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.nums_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 3) (Ps := [3, 2, 2, 3]) (Qs := [5, 2, 5, 1]) (f := A041020) (u0 := 1) (u1 := 3)
    (s := 1) (K := 8) (L := 4) (L2 := 8) (t := 30) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041020, A041020.P15898672771561040029.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 4 < n by omega, show n - 8 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A041020, A041020.P15898672771561040029.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
