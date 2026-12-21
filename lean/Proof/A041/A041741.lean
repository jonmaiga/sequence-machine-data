import Prog.A041.A0417
import Proof.Lib.ContFrac

/-- A041741: Denominators of continued fraction convergents to sqrt(390). -/
theorem A041741.anchor (n : ℕ) :
    (A041741 n : ℝ) = (GenContFract.of (√390 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 390 19 [19, 10, 10, 19] [29, 10, 29, 1] = true := by decide +kernel
  rw [show (√390 : ℝ) = √((390 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 19) (Ps := [19, 10, 10, 19]) (Qs := [29, 10, 29, 1]) (f := A041741) (u0 := 0) (u1 := 1)
    (s := 1) (K := 8) (L := 4) (L2 := 8) (t := 158) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041741, A041741.P733172070155889672.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 4 < n by omega, show n - 8 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A041741, A041741.P733172070155889672.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
