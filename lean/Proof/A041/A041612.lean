import Prog.A041.A0416
import Proof.Lib.ContFrac

/-- A041612: Numerators of continued fraction convergents to sqrt(325). -/
theorem A041612.anchor (n : ℕ) :
    (A041612 n : ℝ) = (GenContFract.of (√325 : ℝ)).nums n := by
  have hv : SequenceProof.SqrtCF.valid 325 18 [18] [1] = true := by decide +kernel
  rw [show (√325 : ℝ) = √((325 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.nums_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 18) (Ps := [18]) (Qs := [1]) (f := A041612) (u0 := 1) (u1 := 18)
    (s := 1) (K := 2) (L := 1) (L2 := 2) (t := 36) (d := -1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041612, A041612.P6957339945434818278.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 1 < n by omega, show n - 2 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A041612, A041612.P6957339945434818278.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
