import SequenceMachineLib.Basic
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# SequenceMachineLib.Ogf

The values of `ogf num den` are the coefficients of the power series `P(x)/Q(x)`: the definitions of the
sequences named "Expansion of P(x)/Q(x)" are the expansions of their generating functions.
-/

namespace SequenceMachineLib

/-- The power series with the coefficients `l` (`l[i]` of `x^i`). -/
noncomputable def series (l : List ℤ) : PowerSeries ℚ :=
  PowerSeries.mk fun i => (l.getD i 0 : ℚ)

theorem ogf_mul (num den : List ℤ) (h : den.getD 0 0 = 1) :
    PowerSeries.mk (fun n => (ogf num den n : ℚ)) * series den = series num := by
  ext n
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ]
  simp only [PowerSeries.coeff_mk, series, Nat.sub_self, h]
  rw [ogf_apply num den n]
  push_cast
  rw [Finset.sum_congr rfl fun i _ => mul_comm (ogf num den i : ℚ) _]
  ring

/-- `ogf num den n` is the coefficient of `x^n` of `P(x)/Q(x)`. -/
theorem ogf_eq_coeff (num den : List ℤ) (h : den.getD 0 0 = 1) (n : ℕ) :
    (ogf num den n : ℚ) = PowerSeries.coeff n (series num * (series den)⁻¹) := by
  have hc : PowerSeries.constantCoeff (series den) ≠ 0 := by
    rw [series, PowerSeries.constantCoeff_mk, h]
    norm_num
  rw [← (PowerSeries.eq_mul_inv_iff_mul_eq hc).mpr (ogf_mul num den h), PowerSeries.coeff_mk]

/-- Past the numerator, the expansion satisfies the linear recurrence of the denominator:
`a n = -∑ j < deg Q, Q[j+1] * a (n - (j+1))`. With it `ogf num den` is a linear recursion like a `rec`, the g.f.
tactic of the export unfolds it. -/
theorem ogf_eq_lags (num den : List ℤ) (n : ℕ) (hn : num.length ≤ n) (hd : den.length ≤ n + 1) :
    ogf num den n = -∑ j ∈ Finset.range (den.length - 1), den.getD (j + 1) 0 * ogf num den (n - (j + 1)) := by
  rw [ogf_apply, List.getD_eq_default _ _ hn, zero_sub, neg_inj]
  rw [← Finset.sum_range_reflect]
  have hsub : Finset.range (den.length - 1) ⊆ Finset.range n := Finset.range_subset_range.mpr (by omega)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j < n := by simp at hj; omega
    rw [show n - (n - 1 - j) = j + 1 by omega, show n - 1 - j = n - (j + 1) by omega]
  · intro j hj hj'
    simp only [Finset.mem_range] at hj hj'
    rw [show n - (n - 1 - j) = j + 1 by omega, List.getD_eq_default _ _ (by omega), zero_mul]

/-- The sum of two polynomials given by their coefficients. -/
def polyAdd : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: polyAdd p q

/-- The product of two polynomials given by their coefficients. -/
def polyMul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: p, q => polyAdd (q.map (a * ·)) (0 :: polyMul p q)

theorem series_nil : series [] = 0 := by
  ext n
  simp [series]

theorem series_cons (a : ℤ) (l : List ℤ) :
    series (a :: l) = PowerSeries.C (a : ℚ) + PowerSeries.X * series l := by
  ext n
  cases n with
  | zero => simp [series]
  | succ n =>
    simp only [series, map_add, PowerSeries.coeff_C, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]
    simp

theorem series_polyAdd (p q : List ℤ) : series (polyAdd p q) = series p + series q := by
  induction p generalizing q with
  | nil => simp [polyAdd, series_nil]
  | cons a p ih =>
    cases q with
    | nil => simp [polyAdd, series_nil]
    | cons b q =>
      rw [polyAdd, series_cons, series_cons, series_cons, ih]
      push_cast
      rw [map_add]
      ring

theorem series_map_mul (a : ℤ) (q : List ℤ) : series (q.map (a * ·)) = PowerSeries.C (a : ℚ) * series q := by
  induction q with
  | nil => simp [series_nil]
  | cons b q ih =>
    rw [List.map_cons, series_cons, series_cons, ih]
    push_cast
    rw [map_mul]
    ring

theorem series_polyMul (p q : List ℤ) : series (polyMul p q) = series p * series q := by
  induction p with
  | nil => simp [polyMul, series_nil]
  | cons a p ih =>
    rw [polyMul, series_polyAdd, series_map_mul, series_cons, series_cons, ih, Int.cast_zero, map_zero]
    ring

/-- The coefficients of a polynomial past its length vanish. -/
theorem coeff_series_mul_eq_zero (p q : List ℤ) (n : ℕ) (hn : p.length + q.length ≤ n + 1) :
    PowerSeries.coeff n (series p * series q) = 0 := by
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.mem_antidiagonal] at hx
  simp only [series, PowerSeries.coeff_mk]
  by_cases h : p.length ≤ x.1
  · rw [List.getD_eq_default _ _ h]
    simp
  · rw [List.getD_eq_default q _ (by omega)]
    simp

/-- The expansion of `P(x)/Q(x)` satisfies the linear recurrence of any multiple `D = Q * R` of the denominator
with `D[0] = 1`, past `P * R`: `a n = -∑ j < deg D, D[j+1] * a (n - (j+1))`. With it the expansions of several
generating functions are recursions of one common denominator (the g.f. tactic of the export, references). -/
theorem ogf_eq_lags_mul (num den r d : List ℤ) (h0 : den.getD 0 0 = 1) (hr : r.getD 0 0 = 1)
    (hd : polyMul den r = d) (n : ℕ) (hn : num.length + r.length ≤ n + 1) (hdl : d.length ≤ n + 1) :
    ogf num den n = -∑ j ∈ Finset.range (d.length - 1), d.getD (j + 1) 0 * ogf num den (n - (j + 1)) := by
  have hd0 : d.getD 0 0 = 1 := by
    rw [← hd]
    cases den with
    | nil => simp at h0
    | cons a p =>
      cases r with
      | nil => simp at hr
      | cons b q =>
        simp only [List.getD_cons_zero] at h0 hr
        simp [polyMul, polyAdd, List.map_cons, h0, hr]
  have hmul : PowerSeries.mk (fun n => (ogf num den n : ℚ)) * series den * series r = series num * series r := by
    rw [ogf_mul num den h0]
  rw [mul_assoc, ← series_polyMul, hd] at hmul
  have hc := congrArg (PowerSeries.coeff n) hmul
  rw [coeff_series_mul_eq_zero num r n hn, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ] at hc
  simp only [PowerSeries.coeff_mk, series, Nat.sub_self, hd0] at hc
  have hT : ∑ j ∈ Finset.range (d.length - 1), (d.getD (j + 1) 0 : ℚ) * (ogf num den (n - (j + 1)) : ℚ) =
      ∑ k ∈ Finset.range n, (ogf num den k : ℚ) * (d.getD (n - k) 0 : ℚ) := by
    rw [← Finset.sum_range_reflect (fun k => (ogf num den k : ℚ) * (d.getD (n - k) 0 : ℚ)) n]
    have hsub : Finset.range (d.length - 1) ⊆ Finset.range n := Finset.range_subset_range.mpr (by omega)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j < n := by simp at hj; omega
      rw [show n - (n - 1 - j) = j + 1 by omega, show n - 1 - j = n - (j + 1) by omega, mul_comm]
    · intro j hj hj'
      simp only [Finset.mem_range] at hj hj'
      rw [show n - (n - 1 - j) = j + 1 by omega, List.getD_eq_default _ _ (by omega)]
      simp
  have hq : (ogf num den n : ℚ) =
      -∑ j ∈ Finset.range (d.length - 1), (d.getD (j + 1) 0 : ℚ) * (ogf num den (n - (j + 1)) : ℚ) := by
    rw [hT]
    push_cast at hc
    linarith
  exact_mod_cast hq

theorem ogf_zero (num den : List ℤ) : ogf num den 0 = num.getD 0 0 := by
  rw [ogf_apply]
  simp

/-- `ogf_apply` at a successor, a simp lemma that evaluates `ogf num den k` at a numeral `k` (with
`Finset.sum_range_succ` and `ogf_zero`) and leaves `ogf num den n` alone. -/
theorem ogf_succ (num den : List ℤ) (n : ℕ) :
    ogf num den (n + 1) = num.getD (n + 1) 0 - ∑ i ∈ Finset.range (n + 1), den.getD (n + 1 - i) 0 * ogf num den i :=
  ogf_apply num den (n + 1)

end SequenceMachineLib
