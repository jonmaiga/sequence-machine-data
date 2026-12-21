import Prog.A041.A0412
import Proof.Lib.ContFrac

/-- A041287: Denominators of continued fraction convergents to sqrt(156). -/
theorem A041287.anchor (n : ℕ) :
    (A041287 n : ℝ) = (GenContFract.of (√156 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 156 12 [12, 12] [12, 1] = true := by decide +kernel
  rw [show (√156 : ℝ) = √((156 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 12) (Ps := [12, 12]) (Qs := [12, 1]) (f := A041287) (u0 := 0) (u1 := 1)
    (s := 1) (K := 4) (L := 2) (L2 := 4) (t := 50) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041287, A041287.P748369230420467140.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 2 < n by omega, show n - 4 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A041287, A041287.P748369230420467140.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
