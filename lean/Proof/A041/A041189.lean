import Prog.A041.A0411
import Proof.Lib.ContFrac

/-- A041189: Denominators of continued fraction convergents to sqrt(105). -/
theorem A041189.anchor (n : ℕ) :
    (A041189 n : ℝ) = (GenContFract.of (√105 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 105 10 [10, 10] [5, 1] = true := by decide +kernel
  rw [show (√105 : ℝ) = √((105 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 10) (Ps := [10, 10]) (Qs := [5, 1]) (f := A041189) (u0 := 0) (u1 := 1)
    (s := 1) (K := 4) (L := 2) (L2 := 4) (t := 82) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041189, A041189.P6225501342174578916.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 2 < n by omega, show n - 4 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A041189, A041189.P6225501342174578916.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
