import Prog.A041.A0411
import Proof.Lib.ContFrac

/-- A041181: Denominators of continued fraction convergents to sqrt(101). -/
theorem A041181.anchor (n : ℕ) :
    (A041181 n : ℝ) = (GenContFract.of (√101 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 101 10 [10] [1] = true := by decide +kernel
  rw [show (√101 : ℝ) = √((101 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 10) (Ps := [10]) (Qs := [1]) (f := A041181) (u0 := 0) (u1 := 1)
    (s := 1) (K := 2) (L := 1) (L2 := 2) (t := 20) (d := -1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041181, A041181.P7418229576895434928.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 1 < n by omega, show n - 2 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A041181, A041181.P7418229576895434928.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
