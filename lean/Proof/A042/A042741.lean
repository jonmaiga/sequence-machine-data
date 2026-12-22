import Prog.A042.A0427
import Proof.Lib.ContFrac

/-- A042741: Denominators of continued fraction convergents to sqrt(901). -/
theorem A042741.anchor (n : ℕ) :
    (A042741 n : ℝ) = (GenContFract.of (√901 : ℝ)).dens n := by
  have hv : SequenceProof.SqrtCF.valid 901 30 [30] [1] = true := by decide +kernel
  rw [show (√901 : ℝ) = √((901 : ℕ) : ℝ) by norm_num, SequenceProof.SqrtCF.dens_of_sqrt hv, Int.cast_inj]
  refine SequenceProof.SqrtCF.eq_sol_of_rec (m := 30) (Ps := [30]) (Qs := [1]) (f := A042741) (u0 := 0) (u1 := 1)
    (s := 1) (K := 2) (L := 1) (L2 := 2) (t := 60) (d := -1)
    rfl rfl (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) (fun n hn => ?_) (fun n hn => ?_) n
  · simp only [A042741, A042741.P12330609725824249185.a]
    rw [SequenceMachineLib.rec_of_le (n := n) _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [show n - 1 < n by omega, show n - 2 < n by omega, ↓reduceIte]
    try push_cast
    try ring
  · simp only [A042741, A042741.P12330609725824249185.a]
    rw [SequenceProof.SqrtCF.rec_eq_seed (n := n) _ _ (by simpa using hn)]
    revert n
    decide +kernel
