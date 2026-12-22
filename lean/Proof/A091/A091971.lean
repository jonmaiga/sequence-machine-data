import Prog.A091.A0919
import Proof.Lib.RatGF

open PowerSeries

/-- A091971: G.f.: (1+x^3)*(1+x^5)*(1+x^6)/((1-x^4)*(1-x^5)*(1-x^6)). -/
theorem A091971.anchor (n : ℕ) :
    (A091971 n : ℚ) = coeff n (((1 + X ^ 3) * (1 + X ^ 5) * (1 + X ^ 6)) * ((1 - X ^ 4) * (1 - X ^ 5) * (1 - X ^ 6))⁻¹) := by
  have h := SequenceProof.RatGF.ogf_eq_coeff_of_cross [1, -1, 0, 0, 1, 0, 0, -1, 1] [1, -1, 0, -1, 1, -1, 1, 0, 1, -1] rfl (P := ((1 + X ^ 3) * (1 + X ^ 5) * (1 + X ^ 6))) (Q := ((1 - X ^ 4) * (1 - X ^ 5) * (1 - X ^ 6)))
    (by simp) (by simp only [SequenceMachineLib.series_cons, SequenceMachineLib.series_nil, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, map_one, map_neg, map_ofNat, map_zero, mul_zero, add_zero]; ring) n
  rw [← h, A091971, A091971.P14898648234058889630.a, SequenceMachineLib.memo_apply]
