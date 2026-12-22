import Prog.A008.A0084
import Proof.Lib.RatGF

open PowerSeries

/-- A008495: Expansion of (1-x^13) / (1-x)^13. -/
theorem A008495.anchor (n : ℕ) :
    (A008495 n : ℚ) = coeff n ((1 - X ^ 13) * ((1 - X) ^ 13)⁻¹) := by
  have h := SequenceProof.RatGF.ogf_eq_coeff_of_cross [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] [1, -12, 66, -220, 495, -792, 924, -792, 495, -220, 66, -12, 1] rfl (P := (1 - X ^ 13)) (Q := ((1 - X) ^ 13))
    (by simp) (by simp only [SequenceMachineLib.series_cons, SequenceMachineLib.series_nil, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, map_one, map_neg, map_ofNat, map_zero, mul_zero, add_zero]; ring) n
  rw [← h, A008495, A008495.P3270464120808226208.a, SequenceMachineLib.memo_apply]
