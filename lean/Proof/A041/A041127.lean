import Prog.A041.A0411
import Proof.Lib.ContFrac

/-- A041127: Denominators of continued fraction convergents to sqrt(72). -/
theorem A041127.anchor (n : ℕ) :
    (A041127 n : ℝ) = (GenContFract.of (√72 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 72 8 [8, 8] [8, 1] = true := by decide +kernel
  rw [show (√72 : ℝ) = √((72 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 8) (Ps := [8, 8]) (Qs := [8, 1]) (f := A041127) (u0 := 0) (u1 := 1)
    (s := 1) (K := 4) (L := 2) (L2 := 4) (t := 34) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041127, A041127.P17322848482928432042.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 2 < n by omega, show n - 4 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A041127, A041127.P17322848482928432042.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
