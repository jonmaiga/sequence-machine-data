import Prog.A042.A0424
import Proof.Lib.ContFrac

/-- A042485: Denominators of continued fraction convergents to sqrt(770). -/
theorem A042485.anchor (n : ℕ) :
    (A042485 n : ℝ) = (GenContFract.of (√770 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 770 27 [27, 14, 14, 27] [41, 14, 41, 1] = true := by decide +kernel
  rw [show (√770 : ℝ) = √((770 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 27) (Ps := [27, 14, 14, 27]) (Qs := [41, 14, 41, 1]) (f := A042485) (u0 := 0) (u1 := 1)
    (s := 1) (K := 8) (L := 4) (L2 := 8) (t := 222) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A042485, A042485.P17330649644404306320.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 4 < n by omega, show n - 8 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A042485, A042485.P17330649644404306320.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
