import Prog.A041.A0412
import Proof.Lib.ContFrac

/-- A041279: Denominators of continued fraction convergents to sqrt(152). -/
theorem A041279.anchor (n : ℕ) :
    (A041279 n : ℝ) = (GenContFract.of (√152 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 152 12 [12, 12] [8, 1] = true := by decide +kernel
  rw [show (√152 : ℝ) = √((152 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 12) (Ps := [12, 12]) (Qs := [8, 1]) (f := A041279) (u0 := 0) (u1 := 1)
    (s := 1) (K := 4) (L := 2) (L2 := 4) (t := 74) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041279, A041279.P17990484177050140652.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 2 < n by omega, show n - 4 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A041279, A041279.P17990484177050140652.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
