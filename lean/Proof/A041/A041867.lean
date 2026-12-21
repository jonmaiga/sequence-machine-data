import Prog.A041.A0418
import Proof.Lib.ContFrac

/-- A041867: Denominators of continued fraction convergents to sqrt(455). -/
theorem A041867.anchor (n : ℕ) :
    (A041867 n : ℝ) = (GenContFract.of (√455 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 455 21 [21, 21] [14, 1] = true := by decide +kernel
  rw [show (√455 : ℝ) = √((455 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 21) (Ps := [21, 21]) (Qs := [14, 1]) (f := A041867) (u0 := 0) (u1 := 1)
    (s := 1) (K := 4) (L := 2) (L2 := 4) (t := 128) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041867, A041867.P8436151594845562776.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 2 < n by omega, show n - 4 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A041867, A041867.P8436151594845562776.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
