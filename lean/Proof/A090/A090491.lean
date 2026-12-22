import Prog.A090.A0904
import Proof.Lib.RatGF

open PowerSeries

/-- A090491: G.f.: (1+x^3+x^4+x^5+x^6+x^9)/((1-x)*(1-x^2)^2*(1-x^3)*(1-x^4)). -/
theorem A090491.anchor (n : ℕ) :
    (A090491 n : ℚ) = coeff n ((1 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6 + X ^ 9) * ((1 - X) * (1 - X ^ 2) ^ 2 * (1 - X ^ 3) * (1 - X ^ 4))⁻¹) := by
  have h := SequenceProof.RatGF.ogf_eq_coeff_of_cross [1, -1, 1, 0, 1, 0, 1, -1, 1] [1, -2, 0, 1, 0, 2, -2, 0, -1, 0, 2, -1] rfl (P := (1 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6 + X ^ 9)) (Q := ((1 - X) * (1 - X ^ 2) ^ 2 * (1 - X ^ 3) * (1 - X ^ 4)))
    (by simp) (by simp only [SequenceMachineLib.series_cons, SequenceMachineLib.series_nil, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, map_one, map_neg, map_ofNat, map_zero, mul_zero, add_zero]; ring) n
  rw [← h, A090491, A090491.P862414221409097924.a, SequenceMachineLib.memo_apply]
