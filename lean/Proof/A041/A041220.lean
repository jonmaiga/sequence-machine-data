import Prog.A041.A0412
import Proof.Lib.ContFrac

/-- A041220: Numerators of continued fraction convergents to sqrt(122). -/
theorem A041220.anchor (n : ℕ) :
    (A041220 n : ℝ) = (GenContFract.of (√122 : ℝ)).nums n := by
  have hv : SequenceProof.SqrtCF.valid 122 11 [11] [1] = true := by decide +kernel
  rw [show (√122 : ℝ) = √((122 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.nums_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 11) (Ps := [11]) (Qs := [1]) (f := A041220) (u0 := 1) (u1 := 11)
    (s := 1) (K := 2) (L := 1) (L2 := 2) (t := 22) (d := -1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041220, A041220.P11159118918413616512.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 1 < n by omega, show n - 2 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A041220, A041220.P11159118918413616512.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
