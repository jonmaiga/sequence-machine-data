import Prog.A041.A0416
import Proof.Lib.ContFrac

/-- A041655: Denominators of continued fraction convergents to sqrt(346). -/
theorem A041655.anchor (n : ℕ) :
    (A041655 n : ℝ) = (GenContFract.of (√346 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 346 18 [18, 4, 11, 4, 18] [22, 15, 15, 22, 1] = true := by decide +kernel
  rw [show (√346 : ℝ) = √((346 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 18) (Ps := [18, 4, 11, 4, 18]) (Qs := [22, 15, 15, 22, 1]) (f := A041655) (u0 := 0) (u1 := 1)
    (s := 1) (K := 10) (L := 5) (L2 := 10) (t := 186) (d := -1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041655, A041655.P2193195156318384531.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 5 < n by omega, show n - 10 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A041655, A041655.P2193195156318384531.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
