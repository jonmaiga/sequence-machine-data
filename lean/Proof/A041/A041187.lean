import Prog.A041.A0411
import Proof.Lib.ContFrac

/-- A041187: Denominators of continued fraction convergents to sqrt(104). -/
theorem A041187.anchor (n : ℕ) :
    (A041187 n : ℝ) = (GenContFract.of (√104 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 104 10 [10, 10] [4, 1] = true := by decide +kernel
  rw [show (√104 : ℝ) = √((104 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 10) (Ps := [10, 10]) (Qs := [4, 1]) (f := A041187) (u0 := 0) (u1 := 1)
    (s := 1) (K := 4) (L := 2) (L2 := 4) (t := 102) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041187, A041187.P9437160457134202649.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 2 < n by omega, show n - 4 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A041187, A041187.P9437160457134202649.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
