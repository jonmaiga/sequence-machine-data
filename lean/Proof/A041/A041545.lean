import Prog.A041.A0415
import Proof.Lib.ContFrac

/-- A041545: Denominators of continued fraction convergents to sqrt(290). -/
theorem A041545.anchor (n : ℕ) :
    (A041545 n : ℝ) = (GenContFract.of (√290 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 290 17 [17] [1] = true := by decide +kernel
  rw [show (√290 : ℝ) = √((290 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 17) (Ps := [17]) (Qs := [1]) (f := A041545) (u0 := 0) (u1 := 1)
    (s := 1) (K := 2) (L := 1) (L2 := 2) (t := 34) (d := -1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041545, A041545.P9868295837258837890.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 1 < n by omega, show n - 2 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A041545, A041545.P9868295837258837890.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
