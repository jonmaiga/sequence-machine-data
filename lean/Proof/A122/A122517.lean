import Prog.A122.A1225
import Proof.Lib.RatGF

open PowerSeries

/-- A122517: G.f.: 1/(1 - x^3 - 2 x^4 + x^5). -/
theorem A122517.anchor (n : ℕ) :
    (A122517 n : ℚ) = coeff n ((1 - X ^ 3 - 2 * X ^ 4 + X ^ 5)⁻¹) := by
  have h := SequenceProof.RatGF.ogf_eq_coeff_of_cross [1] [1, 0, 0, -1, -2, 1] rfl (P := (1)) (Q := (1 - X ^ 3 - 2 * X ^ 4 + X ^ 5))
    (by simp) (by simp only [SequenceMachineLib.series_cons, SequenceMachineLib.series_nil, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, map_one, map_neg, map_ofNat, map_zero, mul_zero, add_zero]; ring) n
  rw [one_mul] at h
  rw [← h, A122517, A122517.P5449583536680177871.a, SequenceMachineLib.memo_apply]
