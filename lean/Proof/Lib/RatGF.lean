import SequenceMachineLib
import Mathlib.Tactic

/-! The anchors of the sequences named "Expansion of P(x)/Q(x)" (or "G.f.: P(x)/Q(x)") state that the terms are the
coefficients of the power series `P * Q⁻¹`, with `P` and `Q` written as in the name. The expansion `ogf num den` of
`SequenceMachineLib` has these coefficients when `num/den` is the same quotient, `num * Q = P * den`, also when the
name writes it unreduced or factored (`ogf_eq_coeff_of_cross`). -/

namespace SequenceProof.RatGF

open PowerSeries SequenceMachineLib

theorem series_ne_zero (den : List ℤ) (h : den.getD 0 0 = 1) : series den ≠ 0 := by
  intro h0
  have h1 := congrArg (coeff 0) h0
  rw [series, coeff_mk, h] at h1
  simp at h1

/-- The expansion of `num/den` is that of `P/Q` when `num * Q = P * den`. -/
theorem ogf_eq_coeff_of_cross (num den : List ℤ) (h : den.getD 0 0 = 1) {P Q : PowerSeries ℚ}
    (hQ : constantCoeff Q ≠ 0) (hx : series num * Q = P * series den) (n : ℕ) :
    (ogf num den n : ℚ) = coeff n (P * Q⁻¹) := by
  have hm : mk (fun n => (ogf num den n : ℚ)) * Q = P := by
    apply mul_right_cancel₀ (series_ne_zero den h)
    rw [mul_right_comm, ogf_mul num den h, hx]
  rw [← (eq_mul_inv_iff_mul_eq hQ).mpr hm, coeff_mk]

/-- The same with the factor `x^o` of a name of a sequence with offset `o`: `num * Q = P' * den` where `P = x^o * P'`. -/
theorem ogf_eq_coeff_of_cross_shift (num den : List ℤ) (h : den.getD 0 0 = 1) {P P' Q : PowerSeries ℚ} (o : ℕ)
    (hQ : constantCoeff Q ≠ 0) (hP : P = X ^ o * P') (hx : series num * Q = P' * series den) (n : ℕ) (hn : o ≤ n) :
    (ogf num den (n - o) : ℚ) = coeff n (P * Q⁻¹) := by
  rw [ogf_eq_coeff_of_cross num den h hQ hx, hP, mul_assoc, coeff_X_pow_mul', ite_cond_eq_true _ _ (eq_true hn)]

/-- The first `n` values of `ogf num den`, by structural recursion: the kernel computes them (`ogf_eq_vals`). -/
def ogfVals (num den : List ℤ) : ℕ → List ℤ
  | 0 => []
  | n + 1 => ogfVals num den n ++
      [num.getD n 0 - ((List.range n).map fun i => den.getD (n - i) 0 * (ogfVals num den n).getD i 0).sum]

theorem ogfVals_length (num den : List ℤ) (n : ℕ) : (ogfVals num den n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ogfVals, ih]

private theorem sum_range_list (f : ℕ → ℤ) (n : ℕ) : ∑ i ∈ Finset.range n, f i = ((List.range n).map f).sum := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, List.range_succ, List.map_append, List.sum_append]; simp

theorem ogfVals_getD (num den : List ℤ) (n : ℕ) :
    ∀ i, i < n → (ogfVals num den n).getD i 0 = SequenceMachineLib.ogf num den i := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi
    have hl := ogfVals_length num den n
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | h
    · rw [ogfVals, List.getD_append _ _ _ _ (by omega), ih i h]
    · subst h
      rw [ogfVals, List.getD_append_right _ _ _ _ (by omega), hl, Nat.sub_self, List.getD_cons_zero,
        SequenceMachineLib.ogf_apply num den i, sum_range_list]
      congr 2
      refine List.map_congr_left fun j hj => ?_
      rw [ih j (List.mem_range.mp hj)]

/-- The value of an `ogf` program, computed. -/
theorem ogf_eq_vals (num den : List ℤ) (n : ℕ) :
    SequenceMachineLib.ogf num den n = (ogfVals num den (n + 1)).getD n 0 :=
  (ogfVals_getD num den (n + 1) n (by omega)).symm

end SequenceProof.RatGF
