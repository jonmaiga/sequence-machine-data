import Prog.A083.A0838
import Proof.Lib.RatGF

open PowerSeries

/-- A083839: G.f.: ( x - 3*x^2 + 6*x^3 - 8*x^4 + 4*x^5 - x^7 ) / (1 - 4*x + 6*x^2 - 5*x^3 + 2*x^4 + x^5 - x^6 + x^7 ). -/
theorem A083839.anchor (n : ℕ) :
    (A083839 n : ℚ) = coeff n ((X - 3 * X ^ 2 + 6 * X ^ 3 - 8 * X ^ 4 + 4 * X ^ 5 - X ^ 7) * (1 - 4 * X + 6 * X ^ 2 - 5 * X ^ 3 + 2 * X ^ 4 + X ^ 5 - X ^ 6 + X ^ 7)⁻¹) := by
  have h := SequenceProof.RatGF.ogf_eq_coeff_of_cross [0, 1, -3, 6, -8, 4, 0, -1] [1, -4, 6, -5, 2, 1, -1, 1] rfl (P := (X - 3 * X ^ 2 + 6 * X ^ 3 - 8 * X ^ 4 + 4 * X ^ 5 - X ^ 7)) (Q := (1 - 4 * X + 6 * X ^ 2 - 5 * X ^ 3 + 2 * X ^ 4 + X ^ 5 - X ^ 6 + X ^ 7))
    (by simp) (by simp only [SequenceMachineLib.series_cons, SequenceMachineLib.series_nil, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, map_one, map_neg, map_ofNat, map_zero, mul_zero, add_zero]; ring) n
  rw [← h, A083839, A083839.P4153771243167630771.a, SequenceMachineLib.memo_apply]
