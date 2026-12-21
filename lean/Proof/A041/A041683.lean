import Prog.A041.A0416
import Proof.Lib.ContFrac

/-- A041683: Denominators of continued fraction convergents to sqrt(360). -/
theorem A041683.anchor (n : ℕ) :
    (A041683 n : ℝ) = (GenContFract.of (√360 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 360 18 [18, 18] [36, 1] = true := by decide +kernel
  rw [show (√360 : ℝ) = √((360 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 18) (Ps := [18, 18]) (Qs := [36, 1]) (f := A041683) (u0 := 0) (u1 := 1)
    (s := 1) (K := 4) (L := 2) (L2 := 4) (t := 38) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041683, A041683.P3389279564901532009.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 2 < n by omega, show n - 4 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A041683, A041683.P3389279564901532009.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
