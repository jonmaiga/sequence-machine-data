import Prog.A041.A0410
import Proof.Lib.ContFrac

/-- A041085: Denominators of continued fraction convergents to sqrt(50). -/
theorem A041085.anchor (n : ℕ) :
    (A041085 n : ℝ) = (GenContFract.of (√50 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 50 7 [7] [1] = true := by decide +kernel
  rw [show (√50 : ℝ) = √((50 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 7) (Ps := [7]) (Qs := [1]) (f := A041085) (u0 := 0) (u1 := 1)
    (s := 1) (K := 2) (L := 1) (L2 := 2) (t := 14) (d := -1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041085, A041085.P15273050580975401867.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 1 < n by omega, show n - 2 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A041085, A041085.P15273050580975401867.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
