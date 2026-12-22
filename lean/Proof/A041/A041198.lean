import Prog.A041.A0411
import Proof.Lib.ContFrac

/-- A041198: Numerators of continued fraction convergents to sqrt(110). -/
theorem A041198.anchor (n : ℕ) :
    (A041198 n : ℝ) = (GenContFract.of (√110 : ℝ)).nums n := by
  have hv : SequenceProof.SqrtCF.valid 110 10 [10, 10] [10, 1] = true := by decide +kernel
  rw [show (√110 : ℝ) = √((110 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.nums_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 10) (Ps := [10, 10]) (Qs := [10, 1]) (f := A041198) (u0 := 1) (u1 := 10)
    (s := 1) (K := 4) (L := 2) (L2 := 4) (t := 42) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041198, A041198.P17033337696546334705.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 2 < n by omega, show n - 4 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A041198, A041198.P17033337696546334705.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
