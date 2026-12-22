import Prog.A115.A1154
import Proof.Lib.RatGF

open PowerSeries

/-- A115412: G.f.: (x - 1)/(x^5 - x^3 - x^2 - x - 1). -/
theorem A115412.anchor (n : ℕ) :
    (A115412 n : ℚ) = coeff n ((X - 1) * (X ^ 5 - X ^ 3 - X ^ 2 - X - 1)⁻¹) := by
  have h := SequenceProof.RatGF.ogf_eq_coeff_of_cross [1, -1] [1, 1, 1, 1, 0, -1] rfl (P := (X - 1)) (Q := (X ^ 5 - X ^ 3 - X ^ 2 - X - 1))
    (by simp) (by simp only [SequenceMachineLib.series_cons, SequenceMachineLib.series_nil, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, map_one, map_neg, map_ofNat, map_zero, mul_zero, add_zero]; ring) n
  rw [← h, A115412, A115412.P13422381437492962097.a, SequenceMachineLib.memo_apply]
