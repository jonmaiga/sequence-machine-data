import Prog.A254.A2540
import Proof.Lib.RatGF

open PowerSeries

/-- A254011: Expansion of (1 - x^18) / ((1 - x^5) * (1 - x^6) * (1 - x^9)) in powers of x. -/
theorem A254011.anchor (n : ℕ) :
    (A254011 n : ℚ) = coeff n ((1 - X ^ 18) * ((1 - X ^ 5) * (1 - X ^ 6) * (1 - X ^ 9))⁻¹) := by
  have h := SequenceProof.RatGF.ogf_eq_coeff_of_cross [1, 0, 0, -1, 0, 0, 1] [1, 0, 0, -1, 0, -1, 0, 0, 1] rfl (P := (1 - X ^ 18)) (Q := ((1 - X ^ 5) * (1 - X ^ 6) * (1 - X ^ 9)))
    (by simp) (by simp only [SequenceMachineLib.series_cons, SequenceMachineLib.series_nil, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, map_one, map_neg, map_ofNat, map_zero, mul_zero, add_zero]; ring) n
  rw [← h, A254011, A254011.P3620395150187198682.a, SequenceMachineLib.memo_apply]
