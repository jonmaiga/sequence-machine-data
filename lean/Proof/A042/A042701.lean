import Prog.A042.A0427
import Proof.Lib.ContFrac

/-- A042701: Denominators of continued fraction convergents to sqrt(880). -/
theorem A042701.anchor (n : ℕ) :
    (A042701 n : ℝ) = (GenContFract.of (√880 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 880 29 [29, 10, 10, 29] [39, 20, 39, 1] = true := by decide +kernel
  rw [show (√880 : ℝ) = √((880 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 29) (Ps := [29, 10, 10, 29]) (Qs := [39, 20, 39, 1]) (f := A042701) (u0 := 0) (u1 := 1)
    (s := 1) (K := 8) (L := 4) (L2 := 8) (t := 178) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A042701, A042701.P15143850389810158012.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 4 < n by omega, show n - 8 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A042701, A042701.P15143850389810158012.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
