import Prog.A041.A0419
import Proof.Lib.ContFrac

/-- A041925: Denominators of continued fraction convergents to sqrt(485). -/
theorem A041925.anchor (n : ℕ) :
    (A041925 n : ℝ) = (GenContFract.of (√485 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 485 22 [22] [1] = true := by decide +kernel
  rw [show (√485 : ℝ) = √((485 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 22) (Ps := [22]) (Qs := [1]) (f := A041925) (u0 := 0) (u1 := 1)
    (s := 1) (K := 2) (L := 1) (L2 := 2) (t := 44) (d := -1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041925, A041925.P15583635226805764172.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 1 < n by omega, show n - 2 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A041925, A041925.P15583635226805764172.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
