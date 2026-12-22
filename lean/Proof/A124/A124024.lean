import Prog.A124.A1240
import Proof.Lib.RatGF

open PowerSeries

/-- A124024: G.f.: 1/(1+2*x-9*x^2-10*x^3+5*x^4). -/
theorem A124024.anchor (n : ℕ) :
    (A124024 n : ℚ) = coeff n ((1 + 2 * X - 9 * X ^ 2 - 10 * X ^ 3 + 5 * X ^ 4)⁻¹) := by
  have h := SequenceProof.RatGF.ogf_eq_coeff_of_cross [1] [1, 2, -9, -10, 5] rfl (P := (1)) (Q := (1 + 2 * X - 9 * X ^ 2 - 10 * X ^ 3 + 5 * X ^ 4))
    (by simp) (by simp only [SequenceMachineLib.series_cons, SequenceMachineLib.series_nil, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, map_one, map_neg, map_ofNat, map_zero, mul_zero, add_zero]; ring) n
  rw [one_mul] at h
  rw [← h, A124024, A124024.P10808439546098973034.a, SequenceMachineLib.memo_apply]
