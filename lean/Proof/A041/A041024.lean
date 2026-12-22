import Prog.A041.A0410
import Proof.Lib.ContFrac

/-- A041024: Numerators of continued fraction convergents to sqrt(17). -/
theorem A041024.anchor (n : ℕ) :
    (A041024 n : ℝ) = (GenContFract.of (√17 : ℝ)).nums n := by
  have hv : SequenceProof.SqrtCF.valid 17 4 [4] [1] = true := by decide +kernel
  rw [show (√17 : ℝ) = √((17 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.nums_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 4) (Ps := [4]) (Qs := [1]) (f := A041024) (u0 := 1) (u1 := 4)
    (s := 1) (K := 2) (L := 1) (L2 := 2) (t := 8) (d := -1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041024, A041024.P8495876778643117956.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 1 < n by omega, show n - 2 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A041024, A041024.P8495876778643117956.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
