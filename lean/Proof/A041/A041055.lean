import Prog.A041.A0410
import Proof.Lib.ContFrac

/-- A041055: Denominators of continued fraction convergents to sqrt(33). -/
theorem A041055.anchor (n : ℕ) :
    (A041055 n : ℝ) = (GenContFract.of (√33 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 33 5 [5, 3, 3, 5] [8, 3, 8, 1] = true := by decide +kernel
  rw [show (√33 : ℝ) = √((33 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 5) (Ps := [5, 3, 3, 5]) (Qs := [8, 3, 8, 1]) (f := A041055) (u0 := 0) (u1 := 1)
    (s := 1) (K := 8) (L := 4) (L2 := 8) (t := 46) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041055, A041055.P5469019340177865612.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 4 < n by omega, show n - 8 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A041055, A041055.P5469019340177865612.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
