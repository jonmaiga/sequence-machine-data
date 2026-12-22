import Prog.A090.A0904
import Proof.Lib.RatGF

open PowerSeries

/-- A090492: G.f.: (1+x^10)/((1-x^2)*(1-x^3)*(1-x^4)*(1-x^5)). -/
theorem A090492.anchor (n : ℕ) :
    (A090492 n : ℚ) = coeff n ((1 + X ^ 10) * ((1 - X ^ 2) * (1 - X ^ 3) * (1 - X ^ 4) * (1 - X ^ 5))⁻¹) := by
  have h := SequenceProof.RatGF.ogf_eq_coeff_of_cross [1, 0, -1, 0, 1, 0, -1, 0, 1] [1, 0, -2, -1, 1, 1, 0, 1, 1, -1, -2, 0, 1] rfl (P := (1 + X ^ 10)) (Q := ((1 - X ^ 2) * (1 - X ^ 3) * (1 - X ^ 4) * (1 - X ^ 5)))
    (by simp) (by simp only [SequenceMachineLib.series_cons, SequenceMachineLib.series_nil, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, map_one, map_neg, map_ofNat, map_zero, mul_zero, add_zero]; ring) n
  rw [← h, A090492, A090492.P5682503915740978560.a, SequenceMachineLib.memo_apply]
