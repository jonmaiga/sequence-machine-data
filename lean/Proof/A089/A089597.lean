import Prog.A089.A0895
import Proof.Lib.RatGF

open PowerSeries

/-- A089597: G.f.: (1+x)*(1+x^3)*(1+x^5)*(1+x^7)/((1-x^2)*(1-x^4)*(1-x^6)*(1-x^8)). -/
theorem A089597.anchor (n : ℕ) :
    (A089597 n : ℚ) = coeff n (((1 + X) * (1 + X ^ 3) * (1 + X ^ 5) * (1 + X ^ 7)) * ((1 - X ^ 2) * (1 - X ^ 4) * (1 - X ^ 6) * (1 - X ^ 8))⁻¹) := by
  have h := SequenceProof.RatGF.ogf_eq_coeff_of_cross [1, -2, 3, -4, 5, -5, 5, -4, 3, -2, 1] [1, -3, 5, -8, 11, -13, 15, -16, 15, -13, 11, -8, 5, -3, 1] rfl (P := ((1 + X) * (1 + X ^ 3) * (1 + X ^ 5) * (1 + X ^ 7))) (Q := ((1 - X ^ 2) * (1 - X ^ 4) * (1 - X ^ 6) * (1 - X ^ 8)))
    (by simp) (by simp only [SequenceMachineLib.series_cons, SequenceMachineLib.series_nil, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, map_one, map_neg, map_ofNat, map_zero, mul_zero, add_zero]; ring) n
  rw [← h, A089597, A089597.P14302633569759008262.a, SequenceMachineLib.memo_apply]
