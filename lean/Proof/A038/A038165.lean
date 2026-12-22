import Prog.A038.A0381
import Proof.Lib.RatGF

open PowerSeries

/-- A038165: G.f.: 1/((1-x)*(1-x^2))^5. -/
theorem A038165.anchor (n : ℕ) :
    (A038165 n : ℚ) = coeff n ((((1 - X) * (1 - X ^ 2)) ^ 5)⁻¹) := by
  have h := SequenceProof.RatGF.ogf_eq_coeff_of_cross [1] [1, -5, 5, 15, -35, -1, 65, -45, -45, 65, -1, -35, 15, 5, -5, 1] rfl (P := (1)) (Q := (((1 - X) * (1 - X ^ 2)) ^ 5))
    (by simp) (by simp only [SequenceMachineLib.series_cons, SequenceMachineLib.series_nil, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, map_one, map_neg, map_ofNat, map_zero, mul_zero, add_zero]; ring) n
  rw [one_mul] at h
  rw [← h, A038165, A038165.P4636053658401242888.a, SequenceMachineLib.memo_apply]
