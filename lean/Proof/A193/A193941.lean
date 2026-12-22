import Prog.A193.A1939
import Proof.Lib.RatGF

open PowerSeries

/-- A193941: G.f.: (1+x^3)/(1-x-x^6). -/
theorem A193941.anchor (n : ℕ) :
    (A193941 n : ℚ) = coeff n ((1 + X ^ 3) * (1 - X - X ^ 6)⁻¹) := by
  have h := SequenceProof.RatGF.ogf_eq_coeff_of_cross [1, 0, 0, 1] [1, -1, 0, 0, 0, 0, -1] rfl (P := (1 + X ^ 3)) (Q := (1 - X - X ^ 6))
    (by simp) (by simp only [SequenceMachineLib.series_cons, SequenceMachineLib.series_nil, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, map_one, map_neg, map_ofNat, map_zero, mul_zero, add_zero]; ring) n
  rw [← h, A193941, A193941.P18356755254150150807.a, SequenceMachineLib.memo_apply]
