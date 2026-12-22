import Prog.A188.A1885
import Proof.Lib.RatGF

open PowerSeries

/-- A188578: Expansion of (1 - x^3) * (1 - x^5) * (1 - x^6) / (1 - x^15) in powers of x. -/
theorem A188578.anchor (n : ℕ) :
    (A188578 n : ℚ) = coeff n (((1 - X ^ 3) * (1 - X ^ 5) * (1 - X ^ 6)) * (1 - X ^ 15)⁻¹) := by
  have h := SequenceProof.RatGF.ogf_eq_coeff_of_cross [1, -1, 0, 0, 0, 0, -1, 1] [1, -1, 0, 1, -1, 1, 0, -1, 1] rfl (P := ((1 - X ^ 3) * (1 - X ^ 5) * (1 - X ^ 6))) (Q := (1 - X ^ 15))
    (by simp) (by simp only [SequenceMachineLib.series_cons, SequenceMachineLib.series_nil, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, map_one, map_neg, map_ofNat, map_zero, mul_zero, add_zero]; ring) n
  rw [← h, A188578, A188578.P16934499551718335768.a, SequenceMachineLib.memo_apply]
