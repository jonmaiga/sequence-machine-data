import Prog.A041.A0417
import Proof.Lib.ContFrac

/-- A041779: Denominators of continued fraction convergents to sqrt(410). -/
theorem A041779.anchor (n : ℕ) :
    (A041779 n : ℝ) = (GenContFract.of (√410 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 410 20 [20, 20] [10, 1] = true := by decide +kernel
  rw [show (√410 : ℝ) = √((410 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 20) (Ps := [20, 20]) (Qs := [10, 1]) (f := A041779) (u0 := 0) (u1 := 1)
    (s := 1) (K := 4) (L := 2) (L2 := 4) (t := 162) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041779, A041779.P16402720629806633835.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 2 < n by omega, show n - 4 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A041779, A041779.P16402720629806633835.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
