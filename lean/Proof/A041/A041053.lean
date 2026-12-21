import Prog.A041.A0410
import Proof.Lib.ContFrac

/-- A041053: Denominators of continued fraction convergents to sqrt(32). -/
theorem A041053.anchor (n : ℕ) :
    (A041053 n : ℝ) = (GenContFract.of (√32 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 32 5 [5, 2, 2, 5] [7, 4, 7, 1] = true := by decide +kernel
  rw [show (√32 : ℝ) = √((32 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 5) (Ps := [5, 2, 2, 5]) (Qs := [7, 4, 7, 1]) (f := A041053) (u0 := 0) (u1 := 1)
    (s := 1) (K := 8) (L := 4) (L2 := 8) (t := 34) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041053, A041053.P12123195284201886834.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 4 < n by omega, show n - 8 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A041053, A041053.P12123195284201886834.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
