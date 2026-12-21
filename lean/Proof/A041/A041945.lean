import Prog.A041.A0419
import Proof.Lib.ContFrac

/-- A041945: Denominators of continued fraction convergents to sqrt(495). -/
theorem A041945.anchor (n : ℕ) :
    (A041945 n : ℝ) = (GenContFract.of (√495 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 495 22 [22, 22] [11, 1] = true := by decide +kernel
  rw [show (√495 : ℝ) = √((495 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 22) (Ps := [22, 22]) (Qs := [11, 1]) (f := A041945) (u0 := 0) (u1 := 1)
    (s := 1) (K := 4) (L := 2) (L2 := 4) (t := 178) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041945, A041945.P17094087469757302406.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 2 < n by omega, show n - 4 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A041945, A041945.P17094087469757302406.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
