import Prog.A041.A0412
import Proof.Lib.ContFrac

/-- A041218: Numerators of continued fraction convergents to sqrt(120). -/
theorem A041218.anchor (n : ℕ) :
    (A041218 n : ℝ) = (GenContFract.of (√120 : ℝ)).nums n := by
  have hv : SequenceProof.SqrtCF.valid 120 10 [10, 10] [20, 1] = true := by decide +kernel
  rw [show (√120 : ℝ) = √((120 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.nums_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 10) (Ps := [10, 10]) (Qs := [20, 1]) (f := A041218) (u0 := 1) (u1 := 10)
    (s := 1) (K := 4) (L := 2) (L2 := 4) (t := 22) (d := 1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A041218, A041218.P15663122427427302237.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 2 < n by omega, show n - 4 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A041218, A041218.P15663122427427302237.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
