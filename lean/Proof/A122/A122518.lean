import Prog.A122.A1225
import Proof.Lib.RatGF

open PowerSeries

/-- A122518: G.f.: 1/(1 -2 x^3 - x^4 + x^5). -/
theorem A122518.anchor (n : ℕ) :
    (A122518 n : ℚ) = coeff n ((1 - 2 * X ^ 3 - X ^ 4 + X ^ 5)⁻¹) := by
  have h := SequenceProof.RatGF.ogf_eq_coeff_of_cross [1] [1, 0, 0, -2, -1, 1] rfl (P := (1)) (Q := (1 - 2 * X ^ 3 - X ^ 4 + X ^ 5))
    (by simp) (by simp only [SequenceMachineLib.series_cons, SequenceMachineLib.series_nil, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, map_one, map_neg, map_ofNat, map_zero, mul_zero, add_zero]; ring) n
  rw [one_mul] at h
  rw [← h, A122518, A122518.P4163835182008851658.a, SequenceMachineLib.memo_apply]
