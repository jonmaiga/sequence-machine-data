import Prog.A127.A1277
import Proof.Lib.RatGF

open PowerSeries

/-- A127790: G.f.: (2*x+4*x^2+4*x^3+4*x^4+2*x^5)/((1-x)^2*(1-x^2)^3*(1-x^3)^4*(1-x^4)). -/
theorem A127790.anchor (n : ℕ) :
    (A127790 n : ℚ) = coeff n ((2 * X + 4 * X ^ 2 + 4 * X ^ 3 + 4 * X ^ 4 + 2 * X ^ 5) * ((1 - X) ^ 2 * (1 - X ^ 2) ^ 3 * (1 - X ^ 3) ^ 4 * (1 - X ^ 4))⁻¹) := by
  have h := SequenceProof.RatGF.ogf_eq_coeff_of_cross [0, 2] [1, -4, 4, 0, 6, -12, -6, 12, 9, 4, -28, 4, 9, 12, -6, -12, 6, 0, 4, -4, 1] rfl (P := (2 * X + 4 * X ^ 2 + 4 * X ^ 3 + 4 * X ^ 4 + 2 * X ^ 5)) (Q := ((1 - X) ^ 2 * (1 - X ^ 2) ^ 3 * (1 - X ^ 3) ^ 4 * (1 - X ^ 4)))
    (by simp) (by simp only [SequenceMachineLib.series_cons, SequenceMachineLib.series_nil, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, map_one, map_neg, map_ofNat, map_zero, mul_zero, add_zero]; ring) n
  rw [← h, A127790, A127790.P5792481007171978486.a, SequenceMachineLib.memo_apply]
