import Prog.A042.A0425
import Proof.Lib.ContFrac

/-- A042513: Denominators of continued fraction convergents to sqrt(785). -/
theorem A042513.anchor (n : ℕ) :
    (A042513 n : ℝ) = (GenContFract.of (√785 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 785 28 [28] [1] = true := by decide +kernel
  rw [show (√785 : ℝ) = √((785 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 28) (Ps := [28]) (Qs := [1]) (f := A042513) (u0 := 0) (u1 := 1)
    (s := 1) (K := 2) (L := 1) (L2 := 2) (t := 56) (d := -1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A042513, A042513.P7842400077651823684.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 1 < n by omega, show n - 2 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A042513, A042513.P7842400077651823684.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
