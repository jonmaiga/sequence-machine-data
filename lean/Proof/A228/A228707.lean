import Prog.A228.A2287
import Proof.Lib.RatGF

open PowerSeries

/-- A228707: G.f.: (1-3*x+5*x^2-5*x^3+5*x^4-5*x^5+5*x^6-3*x^7+x^8)/((1-x)^4*(1+x^4)*(1+x^2)^2). -/
theorem A228707.anchor (n : ℕ) :
    (A228707 n : ℚ) = coeff n ((1 - 3 * X + 5 * X ^ 2 - 5 * X ^ 3 + 5 * X ^ 4 - 5 * X ^ 5 + 5 * X ^ 6 - 3 * X ^ 7 + X ^ 8) * ((1 - X) ^ 4 * (1 + X ^ 4) * (1 + X ^ 2) ^ 2)⁻¹) := by
  have h := SequenceProof.RatGF.ogf_eq_coeff_of_cross [1, -3, 5, -5, 5, -5, 5, -3, 1] [1, -4, 8, -12, 15, -16, 16, -16, 15, -12, 8, -4, 1] rfl (P := (1 - 3 * X + 5 * X ^ 2 - 5 * X ^ 3 + 5 * X ^ 4 - 5 * X ^ 5 + 5 * X ^ 6 - 3 * X ^ 7 + X ^ 8)) (Q := ((1 - X) ^ 4 * (1 + X ^ 4) * (1 + X ^ 2) ^ 2))
    (by simp) (by simp only [SequenceMachineLib.series_cons, SequenceMachineLib.series_nil, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, map_one, map_neg, map_ofNat, map_zero, mul_zero, add_zero]; ring) n
  rw [← h, A228707, A228707.P11495089545065310332.a, SequenceMachineLib.memo_apply]
