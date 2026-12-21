import Prog.A042.A0428
import Proof.Lib.ContFrac

/-- A042861: Denominators of continued fraction convergents to sqrt(962). -/
theorem A042861.anchor (n : ℕ) :
    (A042861 n : ℝ) = (GenContFract.of (√962 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 962 31 [31] [1] = true := by decide +kernel
  rw [show (√962 : ℝ) = √((962 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 31) (Ps := [31]) (Qs := [1]) (f := A042861) (u0 := 0) (u1 := 1)
    (s := 1) (K := 2) (L := 1) (L2 := 2) (t := 62) (d := -1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A042861, A042861.P1691232867620787353.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 1 < n by omega, show n - 2 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A042861, A042861.P1691232867620787353.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
