import Prog.A041.A0418
import Proof.Lib.ContFrac

/-- A041840: Numerators of continued fraction convergents to sqrt(442). -/
theorem A041840.anchor (n : ℕ) :
    (A041840 n : ℝ) = (GenContFract.of (√442 : ℝ)).nums n := by
  have hv : SequenceProof.SqrtCF.valid 442 21 [21] [1] = true := by decide +kernel
  rw [show (√442 : ℝ) = √((442 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.nums_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 21) (Ps := [21]) (Qs := [1]) (f := A041840) (u0 := 1) (u1 := 21)
    (s := 1) (K := 2) (L := 1) (L2 := 2) (t := 42) (d := -1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041840, A041840.P15357013018955268593.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 1 < n by omega, show n - 2 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A041840, A041840.P15357013018955268593.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
