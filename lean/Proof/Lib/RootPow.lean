import SequenceMachineLib
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Powers of the `r`-th root of `x`, `(x ^ (1 / r)) ^ n = x ^ (n / r)`, and of the square root,
`√x ^ n = x ^ (n / 2) = √(x ^ n)`; `⌊√k ^ n⌋ = Nat.sqrt (k ^ n)`; for `x ≥ 0` the rounding half away from zero of the
programs is Mathlib's `round` (half up). -/

namespace SequenceProof.RootPow

theorem root_pow {x : ℝ} (hx : 0 ≤ x) (r : ℝ) (n : ℕ) : (x ^ ((1 : ℝ) / r)) ^ n = x ^ ((n : ℝ) / r) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  ring_nf

theorem sqrt_pow_rpow {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : √x ^ n = x ^ ((n : ℝ) / 2) := by
  rw [Real.rpow_div_two_eq_sqrt _ hx, Real.rpow_natCast]

theorem sqrt_pow {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : √x ^ n = √(x ^ n) := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx, ← Real.rpow_natCast x,
    ← Real.rpow_mul hx]
  ring_nf

theorem floor_sqrt_pow (k n : ℕ) : ⌊√(k : ℝ) ^ n⌋ = (Nat.sqrt (k ^ n) : ℤ) := by
  rw [sqrt_pow (Nat.cast_nonneg k), ← Real.floor_real_sqrt_eq_nat_sqrt]
  push_cast
  rfl

theorem roundAway_eq_round {x : ℝ} (hx : 0 ≤ x) : SequenceMachineLib.roundAway x = round x := by
  simp only [SequenceMachineLib.roundAway, hx, ↓reduceIte, round_eq]

end SequenceProof.RootPow
