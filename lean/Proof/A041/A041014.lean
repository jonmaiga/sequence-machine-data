import Prog.A041.A0410
import Proof.Lib.ContFrac

/-- A041014: Numerators of continued fraction convergents to sqrt(11). -/
theorem A041014.anchor (n : ℕ) :
    (A041014 n : ℝ) = (GenContFract.of (√11 : ℝ)).nums n := by
  have hv : SequenceProof.SqrtCF.valid 11 3 [3, 3] [2, 1] = true := by decide +kernel
  rw [show (√11 : ℝ) = √((11 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.nums_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 3) (Ps := [3, 3]) (Qs := [2, 1]) (f := A041014) (u0 := 1) (u1 := 3)
    (s := 1) (K := 4) (L := 2) (L2 := 4) (t := 20) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041014, A041014.P4734597588293575210.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 2 < n by omega, show n - 4 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A041014, A041014.P4734597588293575210.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
