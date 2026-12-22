import Prog.A041.A0417
import Proof.Lib.ContFrac

/-- A041721: Denominators of continued fraction convergents to sqrt(380). -/
theorem A041721.anchor (n : ℕ) :
    (A041721 n : ℝ) = (GenContFract.of (√380 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 380 19 [19, 19] [19, 1] = true := by decide +kernel
  rw [show (√380 : ℝ) = √((380 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 19) (Ps := [19, 19]) (Qs := [19, 1]) (f := A041721) (u0 := 0) (u1 := 1)
    (s := 1) (K := 4) (L := 2) (L2 := 4) (t := 78) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041721, A041721.P5451394667738300407.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 2 < n by omega, show n - 4 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A041721, A041721.P5451394667738300407.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
