import Prog.A098.A0985
import Proof.Lib.RatGF

open PowerSeries

/-- A098554: G.f.: x*(1-x^2)/((1+x^2)*(1+x+x^2)). -/
theorem A098554.anchor (n : ℕ) :
    (A098554 n : ℚ) = coeff n ((X * (1 - X ^ 2)) * ((1 + X ^ 2) * (1 + X + X ^ 2))⁻¹) := by
  have h := SequenceProof.RatGF.ogf_eq_coeff_of_cross [0, 1, 0, -1] [1, 1, 2, 1, 1] rfl (P := (X * (1 - X ^ 2))) (Q := ((1 + X ^ 2) * (1 + X + X ^ 2)))
    (by simp) (by simp only [SequenceMachineLib.series_cons, SequenceMachineLib.series_nil, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, map_one, map_neg, map_ofNat, map_zero, mul_zero, add_zero]; ring) n
  rw [← h, A098554, A098554.P7705384674583934779.a, SequenceMachineLib.memo_apply]
