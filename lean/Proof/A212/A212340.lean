import Prog.A212.A2123
import Proof.Lib.RatGF

open PowerSeries

/-- A212340: G.f.: 1/(1-x-x^2-2*x^3-5*x^4). -/
theorem A212340.anchor (n : ℕ) :
    (A212340 n : ℚ) = coeff n ((1 - X - X ^ 2 - 2 * X ^ 3 - 5 * X ^ 4)⁻¹) := by
  have h := SequenceProof.RatGF.ogf_eq_coeff_of_cross [1] [1, -1, -1, -2, -5] rfl (P := (1)) (Q := (1 - X - X ^ 2 - 2 * X ^ 3 - 5 * X ^ 4))
    (by simp) (by simp only [SequenceMachineLib.series_cons, SequenceMachineLib.series_nil, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, map_one, map_neg, map_ofNat, map_zero, mul_zero, add_zero]; ring) n
  rw [one_mul] at h
  rw [← h, A212340, A212340.P7397349170739899536.a, SequenceMachineLib.memo_apply]
