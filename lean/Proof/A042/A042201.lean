import Prog.A042.A0422
import Proof.Lib.ContFrac

/-- A042201: Denominators of continued fraction convergents to sqrt(626). -/
theorem A042201.anchor (n : ℕ) :
    (A042201 n : ℝ) = (GenContFract.of (√626 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 626 25 [25] [1] = true := by decide +kernel
  rw [show (√626 : ℝ) = √((626 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 25) (Ps := [25]) (Qs := [1]) (f := A042201) (u0 := 0) (u1 := 1)
    (s := 1) (K := 2) (L := 1) (L2 := 2) (t := 50) (d := -1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A042201, A042201.P6551765343286267054.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 1 < n by omega, show n - 2 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A042201, A042201.P6551765343286267054.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
