import Prog.A193.A1939
import Proof.Lib.RatGF

open PowerSeries

/-- A193942: G.f.: (1+x^4)/(1-x-x^8). -/
theorem A193942.anchor (n : ℕ) :
    (A193942 n : ℚ) = coeff n ((1 + X ^ 4) * (1 - X - X ^ 8)⁻¹) := by
  have h := SequenceProof.RatGF.ogf_eq_coeff_of_cross [1, 0, 0, 0, 1] [1, -1, 0, 0, 0, 0, 0, 0, -1] rfl (P := (1 + X ^ 4)) (Q := (1 - X - X ^ 8))
    (by simp) (by simp only [SequenceMachineLib.series_cons, SequenceMachineLib.series_nil, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, map_one, map_neg, map_ofNat, map_zero, mul_zero, add_zero]; ring) n
  rw [← h, A193942, A193942.P12867416340150658591.a, SequenceMachineLib.memo_apply]
