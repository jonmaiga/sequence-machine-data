import Prog.A228.A2284
import Proof.A000.A000005
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Algebra.Ring.Parity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.ArithmeticFunction.Misc

open SequenceMachineLib


/-! `A228441 m` is the integer nearest the sum of `(-1)^{d + m/d}` over the divisors of `m`.
That exponent is even exactly when the two factors have the same 2-adic size, so the sum is
`(v - 3) τ(m / 2^v)` for `v = v₂(m) > 0`, and `τ(m)` when `m` is odd. The linear combination of
`τ(m)` and `τ(2m)` has the same value. -/

private def sgn (m d : ℕ) : ℤ :=
  if Even (d + m / d) then 1 else -1

private theorem roundAway_int (k : ℤ) : roundAway (k : ℝ) = k := by
  rw [roundAway]
  by_cases hk : 0 ≤ (k : ℝ)
  · rw [ite_eq_left hk]
    refine Int.floor_eq_iff.mpr ⟨?_, ?_⟩
    · exact le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1 / 2)
    · linarith
  · rw [ite_eq_right hk]
    have hfl : ⌊(-k : ℝ) + 1 / 2⌋ = -k := by
      rw [Int.floor_eq_iff, Int.cast_neg]
      refine ⟨?_, ?_⟩
      · exact le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1 / 2)
      · linarith
    rw [hfl]
    omega

private theorem split_two (m : ℕ) (hm : m ≠ 0) :
    m = 2 ^ m.factorization 2 * (m / 2 ^ m.factorization 2) ∧
      Odd (m / 2 ^ m.factorization 2) := by
  set v := m.factorization 2
  have hdvd : 2 ^ v ∣ m := (Nat.prime_two.pow_dvd_iff_le_factorization hm).mpr le_rfl
  refine ⟨(Nat.mul_div_cancel' hdvd).symm, ?_⟩
  rw [Nat.odd_iff]
  have hnot : ¬ 2 ∣ m / 2 ^ v := by
    intro h2
    have hmul : 2 ^ v * 2 ∣ 2 ^ v * (m / 2 ^ v) := Nat.mul_dvd_mul_left _ h2
    rw [Nat.mul_div_cancel' hdvd, ← pow_succ] at hmul
    have := (Nat.prime_two.pow_dvd_iff_le_factorization hm).mp hmul
    omega
  rcases Nat.mod_two_eq_zero_or_one (m / 2 ^ v) with h | h
  · exact absurd (Nat.dvd_of_mod_eq_zero h) hnot
  · exact h

private theorem factorization_two_mul_odd {v t : ℕ} (ht : Odd t) (ht0 : t ≠ 0) :
    (2 ^ v * t).factorization 2 = v := by
  rw [Nat.factorization_mul (pow_ne_zero _ two_ne_zero) ht0, Finsupp.add_apply, Nat.factorization_pow,
    Finsupp.smul_apply, Nat.prime_two.factorization_self, smul_eq_mul, mul_one]
  have ht2 : ¬ 2 ∣ t := by
    intro hd
    exact (Nat.not_even_iff_odd.mpr ht) (even_iff_two_dvd.mpr hd)
  simp [Nat.factorization_eq_zero_of_not_dvd ht2]

private theorem odd_of_two_valuation_zero {n : ℕ} (hn : n ≠ 0) (h : n.factorization 2 = 0) :
    Odd n := by
  rw [Nat.odd_iff]
  have hnot : ¬ 2 ∣ n := by
    intro hd
    have := (Nat.prime_two.dvd_iff_one_le_factorization hn).mp hd
    omega
  rcases Nat.mod_two_eq_zero_or_one n with hmod | hmod
  · exact absurd (Nat.dvd_of_mod_eq_zero hmod) hnot
  · exact hmod

private theorem odd_iff_val_zero {n : ℕ} (hn : n ≠ 0) : Odd n ↔ n.factorization 2 = 0 := by
  constructor
  · intro ho
    exact Nat.factorization_eq_zero_of_not_dvd (by
      intro hd
      exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr hd))
  · exact odd_of_two_valuation_zero hn

private theorem odd_of_dvd_odd {s t : ℕ} (ht : Odd t) (hs : s ∣ t) : Odd s := by
  rw [← Nat.not_even_iff_odd] at ht ⊢
  intro he
  exact ht (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp he) hs))

private theorem summand_eq {n d : ℕ} (hdvd : d ∣ n + 1) (hd : d ≠ 0) :
    (-1 : ℝ) ^ ((d : ℚ) + (n + 1 : ℚ) / (d : ℚ) : ℝ) = (sgn (n + 1) d : ℝ) := by
  have hn : (n + 1 : ℚ) = ((n + 1 : ℕ) : ℚ) := by rw [Nat.cast_add, Nat.cast_one]
  have hdQ : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  have hdiv : ((n + 1 : ℕ) : ℚ) / (d : ℚ) = (((n + 1) / d : ℕ) : ℚ) :=
    (Nat.cast_div hdvd hdQ).symm
  have hexp : ((d : ℚ) + (n + 1 : ℚ) / (d : ℚ) : ℝ) = ((d + (n + 1) / d : ℕ) : ℝ) := by
    have hQ : (d : ℚ) + (n + 1 : ℚ) / (d : ℚ) = ((d + (n + 1) / d : ℕ) : ℚ) := by
      rw [hn, hdiv, ← Nat.cast_add]
    simpa [Rat.cast_add, Rat.cast_div, Rat.cast_natCast] using
      congr_arg (fun q : ℚ => (q : ℝ)) hQ
  rw [hexp, Real.rpow_natCast, sgn]
  by_cases he : Even (d + (n + 1) / d)
  · simp [he, Even.neg_one_pow he]
  · simp [he, Odd.neg_one_pow (Nat.not_even_iff_odd.mp he)]

private theorem sum_summand (n : ℕ) :
    ∑ d ∈ (n + 1).divisors, (-1 : ℝ) ^ ((d : ℚ) + (n + 1 : ℚ) / (d : ℚ) : ℝ) =
      ↑(∑ d ∈ (n + 1).divisors, sgn (n + 1) d) := by
  rw [Int.cast_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  exact summand_eq (Nat.dvd_of_mem_divisors hd) (by
    rintro rfl
    have : n + 1 = 0 := Nat.eq_zero_of_zero_dvd (Nat.dvd_of_mem_divisors hd)
    omega)

private theorem sum_two_points (v : ℕ) (hv : v ≠ 0) (c : ℤ) :
    (∑ a ∈ Finset.range (v + 1), if a = 0 ∨ a = v then c else 0) = 2 * c := by
  have hvpos : 0 < v := Nat.pos_of_ne_zero hv
  have hmem : 0 ∈ Finset.range v := Finset.mem_range.mpr hvpos
  have hinner : ∀ a ∈ Finset.range v,
      (if a = 0 ∨ a = v then c else 0) = (if a = 0 then c else 0) := by
    intro a ha
    simp [ne_of_lt (Finset.mem_range.mp ha)]
  have hsum : ∑ a ∈ Finset.range v, (if a = 0 ∨ a = v then c else 0) = c := by
    rw [Finset.sum_congr rfl hinner]
    refine Finset.sum_eq_single_of_mem 0 hmem ?_
    intro b _ hb0
    rw [ite_eq_right hb0]
  rw [Finset.sum_range_succ, hsum]
  have hlast : (if v = 0 ∨ v = v then c else 0) = c := by simp
  rw [hlast]
  ring

private theorem sum_piece (v : ℕ) (c : ℤ) :
    (∑ a ∈ Finset.range (v + 1), if (a = 0 ↔ a = v) then c else -c) =
      if v = 0 then c else ((v : ℤ) - 3) * c := by
  by_cases hv : v = 0
  · subst hv
    simp
  · have hterm : ∀ a ∈ Finset.range (v + 1),
        (if (a = 0 ↔ a = v) then c else -c) =
          c - (if a = 0 ∨ a = v then 2 * c else 0) := by
      intro a _
      by_cases h0 : a = 0
      · subst h0
        by_cases hav : (0 : ℕ) = v
        · exact absurd hav.symm hv
        · simp [hav]
          ring
      · by_cases hav : a = v
        · subst hav
          simp [h0, hv]
          ring
        · simp [h0, hav]
    rw [ite_eq_right hv, Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, sum_two_points v hv (2 * c), Nat.cast_add, Nat.cast_one]
    ring

private theorem neg_one_pow_split {v t : ℕ} (ht : Odd t) :
    (-1 : ℤ) ^ (2 ^ v * t) = if v = 0 then -1 else 1 := by
  by_cases h0 : v = 0
  · simp [h0, Odd.neg_one_pow ht]
  · have he : Even (2 ^ v * t) :=
      Even.mul_right ((Nat.even_pow).mpr ⟨even_two, h0⟩) t
    simp [h0, Even.neg_one_pow he]

private theorem sign_of_valuation {v t d : ℕ} (ht : Odd t) (ht0 : t ≠ 0)
    (hdvd : d ∣ 2 ^ v * t) (hd : d ≠ 0) :
    sgn (2 ^ v * t) d =
      if (d.factorization 2 = 0 ↔ d.factorization 2 = v) then 1 else -1 := by
  have hv : (2 ^ v * t).factorization 2 = v := factorization_two_mul_odd ht ht0
  have hm0 : 2 ^ v * t ≠ 0 := mul_ne_zero (pow_ne_zero _ two_ne_zero) ht0
  have hq0 : (2 ^ v * t) / d ≠ 0 := by
    have hpos : 0 < 2 ^ v * t := Nat.pos_of_ne_zero hm0
    exact (Nat.div_pos (Nat.le_of_dvd hpos hdvd) (Nat.pos_of_ne_zero hd)).ne'
  have hfacq : ((2 ^ v * t) / d).factorization 2 = v - d.factorization 2 := by
    rw [Nat.factorization_div hdvd, Finsupp.tsub_apply, hv]
  have hle : d.factorization 2 ≤ v := by
    have hle' := (Nat.factorization_le_iff_dvd hd hm0).mpr hdvd
    simpa [hv] using hle' 2
  have hdE : Even d ↔ d.factorization 2 ≠ 0 := by
    rw [← Nat.not_odd_iff_even, odd_iff_val_zero hd]
  have hqE : Even ((2 ^ v * t) / d) ↔ d.factorization 2 ≠ v := by
    rw [← Nat.not_odd_iff_even, odd_iff_val_zero hq0, hfacq]
    omega
  have he : Even (d + (2 ^ v * t) / d) ↔
      (d.factorization 2 = 0 ↔ d.factorization 2 = v) := by
    rw [Nat.even_add, hdE, hqE, not_iff_not]
  rw [sgn]
  by_cases hev : Even (d + (2 ^ v * t) / d)
  · simp [hev, he.mp hev]
  · have hnot : ¬ (d.factorization 2 = 0 ↔ d.factorization 2 = v) := fun h => hev (he.mpr h)
    simp [hev, hnot]

private theorem sum_decompose {v t : ℕ} (ht : Odd t) (ht0 : t ≠ 0) (f : ℕ → ℤ) :
    ∑ d ∈ (2 ^ v * t).divisors, f d =
      ∑ p ∈ Finset.range (v + 1) ×ˢ t.divisors, f (2 ^ p.1 * p.2) := by
  classical
  refine Finset.sum_bij'
    (fun d _ => (d.factorization 2, d / 2 ^ d.factorization 2))
    (fun p _ => 2 ^ p.1 * p.2) ?_ ?_ ?_ ?_ ?_
  · intro d hd
    have hdvd := Nat.dvd_of_mem_divisors hd
    have hd0 : d ≠ 0 := by
      rintro rfl
      simp at hd
    have hm0 : 2 ^ v * t ≠ 0 := mul_ne_zero (pow_ne_zero _ two_ne_zero) ht0
    have ha_le : d.factorization 2 ≤ v := by
      have hle := (Nat.factorization_le_iff_dvd hd0 hm0).mpr hdvd
      simpa [factorization_two_mul_odd ht ht0] using hle 2
    have hpow : 2 ^ d.factorization 2 ∣ d :=
      (Nat.prime_two.pow_dvd_iff_le_factorization hd0).mpr le_rfl
    have hs0 : d / 2 ^ d.factorization 2 ≠ 0 := by
      intro h
      have : d = 0 := by rw [← Nat.mul_div_cancel' hpow, h, mul_zero]
      exact hd0 this
    have hpowf : (2 ^ d.factorization 2).factorization 2 = d.factorization 2 := by
      simpa [mul_one] using
        factorization_two_mul_odd (v := d.factorization 2) (t := 1) (by decide : Odd 1) one_ne_zero
    have hfacs : (d / 2 ^ d.factorization 2).factorization 2 = 0 := by
      rw [Nat.factorization_div hpow, Finsupp.tsub_apply, hpowf, Nat.sub_self]
    have hsodd : Odd (d / 2 ^ d.factorization 2) := odd_of_two_valuation_zero hs0 hfacs
    have hs_dvd_d : d / 2 ^ d.factorization 2 ∣ d := by
      refine ⟨2 ^ d.factorization 2, ?_⟩
      rw [mul_comm]
      exact (Nat.mul_div_cancel' hpow).symm
    have hs_dvd_t : d / 2 ^ d.factorization 2 ∣ t := by
      have hcop := (Odd.coprime_two_right hsodd).pow_right v
      exact (Nat.Coprime.dvd_mul_left hcop).mp (hs_dvd_d.trans hdvd)
    exact Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ha_le), Nat.mem_divisors.mpr ⟨hs_dvd_t, ht0⟩⟩
  · intro p hp
    obtain ⟨ha, hs⟩ := Finset.mem_product.mp hp
    have ha_le : p.1 ≤ v := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    exact Nat.mem_divisors.mpr
      ⟨Nat.mul_dvd_mul (pow_dvd_pow 2 ha_le) (Nat.dvd_of_mem_divisors hs),
        mul_ne_zero (pow_ne_zero _ two_ne_zero) ht0⟩
  · intro d hd
    have hd0 : d ≠ 0 := by
      rintro rfl
      simp at hd
    exact Nat.mul_div_cancel' ((Nat.prime_two.pow_dvd_iff_le_factorization hd0).mpr le_rfl)
  · intro p hp
    obtain ⟨_, hs⟩ := Finset.mem_product.mp hp
    have hs0 : p.2 ≠ 0 := by
      intro h
      have : 0 ∈ t.divisors := by simpa [h] using hs
      exact ht0 (Nat.eq_zero_of_zero_dvd (Nat.mem_divisors.mp this).1)
    have hf : (2 ^ p.1 * p.2).factorization 2 = p.1 :=
      factorization_two_mul_odd (odd_of_dvd_odd ht (Nat.dvd_of_mem_divisors hs)) hs0
    refine Prod.ext hf ?_
    rw [hf]
    exact Nat.mul_div_cancel_left _ (pow_pos (by decide : 0 < 2) _)
  · intro d hd
    have hd0 : d ≠ 0 := by
      rintro rfl
      simp at hd
    rw [Nat.mul_div_cancel' ((Nat.prime_two.pow_dvd_iff_le_factorization hd0).mpr le_rfl)]

private theorem sign_sum_closed (m : ℕ) (hm : 1 ≤ m) :
    ∑ d ∈ m.divisors, sgn m d =
      if m.factorization 2 = 0 then ((m / 2 ^ m.factorization 2).divisors.card : ℤ)
      else ((m.factorization 2 : ℤ) - 3) * (m / 2 ^ m.factorization 2).divisors.card := by
  obtain ⟨hmul, ht⟩ := split_two m (by omega)
  set v := m.factorization 2 with hv
  set t := m / 2 ^ v with htdef
  have hmul' : m = 2 ^ v * t := by simpa [hv, htdef] using hmul
  have ht0 : t ≠ 0 := by
    intro h
    have : m = 0 := by rw [hmul', h, mul_zero]
    omega
  have ht' : Odd t := by simpa [hv, htdef] using ht
  have hdivs : m.divisors = (2 ^ v * t).divisors := by rw [hmul']
  have hgoal :
      (if v = 0 then (t.divisors.card : ℤ) else ((v : ℤ) - 3) * t.divisors.card) =
        if m.factorization 2 = 0 then ((m / 2 ^ m.factorization 2).divisors.card : ℤ)
        else ((m.factorization 2 : ℤ) - 3) * (m / 2 ^ m.factorization 2).divisors.card := by
    simp [hv, htdef]
  rw [hdivs]
  have hsgn : ∀ d ∈ (2 ^ v * t).divisors, sgn (2 ^ v * t) d =
      if (d.factorization 2 = 0 ↔ d.factorization 2 = v) then 1 else -1 := by
    intro d hd
    have hd0 : d ≠ 0 := by
      rintro rfl
      simp at hd
    exact sign_of_valuation ht' ht0 (Nat.dvd_of_mem_divisors hd) hd0
  have hsgn_m : ∀ d ∈ (2 ^ v * t).divisors, sgn m d = sgn (2 ^ v * t) d := by
    intro d hd
    simp [sgn, hmul']
  rw [Finset.sum_congr rfl (fun d hd => (hsgn_m d hd).trans (hsgn d hd)), sum_decompose ht' ht0]
  have hval : ∀ p ∈ Finset.range (v + 1) ×ˢ t.divisors,
      (if ((2 ^ p.1 * p.2).factorization 2 = 0 ↔ (2 ^ p.1 * p.2).factorization 2 = v) then (1 : ℤ)
        else -1) = if (p.1 = 0 ↔ p.1 = v) then 1 else -1 := by
    intro p hp
    obtain ⟨_, hs⟩ := Finset.mem_product.mp hp
    have hs0 : p.2 ≠ 0 := by
      intro h
      have : 0 ∈ t.divisors := by simpa [h] using hs
      exact ht0 (Nat.eq_zero_of_zero_dvd (Nat.mem_divisors.mp this).1)
    rw [factorization_two_mul_odd (odd_of_dvd_odd ht' (Nat.dvd_of_mem_divisors hs)) hs0]
  rw [Finset.sum_congr rfl hval]
  rw [Finset.sum_product]
  have hconst : ∀ a ∈ Finset.range (v + 1),
      ∑ _s ∈ t.divisors, (if (a = 0 ↔ a = v) then (1 : ℤ) else -1) =
        if (a = 0 ↔ a = v) then (t.divisors.card : ℤ) else -((t.divisors.card : ℤ)) := by
    intro a _
    by_cases h : a = 0 ↔ a = v
    · simp [h, Finset.sum_const, nsmul_eq_mul]
    · simp [h, Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sum_congr rfl hconst, sum_piece v (t.divisors.card : ℤ), hgoal]

private theorem card_pow_mul {v t : ℕ} (ht : Odd t) (ht0 : t ≠ 0) :
    (2 ^ v * t).divisors.card = (v + 1) * t.divisors.card := by
  have h := sum_decompose (v := v) ht ht0 (fun _ => (1 : ℤ))
  simp only [Finset.sum_const, Finset.card_product, Finset.card_range, nsmul_eq_mul, mul_one] at h
  exact_mod_cast h

private theorem formula_closed (m : ℕ) (hm : 1 ≤ m) :
    5 * A000005 m - (3 + (-1 : ℤ) ^ m) * A000005 (2 * m) =
      if m.factorization 2 = 0 then ((m / 2 ^ m.factorization 2).divisors.card : ℤ)
      else ((m.factorization 2 : ℤ) - 3) * (m / 2 ^ m.factorization 2).divisors.card := by
  obtain ⟨hmul, ht⟩ := split_two m (by omega)
  set v := m.factorization 2 with hv
  set t := m / 2 ^ v with htdef
  have hmul' : m = 2 ^ v * t := by simpa [hv, htdef] using hmul
  have ht0 : t ≠ 0 := by
    intro h
    have : m = 0 := by rw [hmul', h, mul_zero]
    omega
  have ht' : Odd t := by simpa [hv, htdef] using ht
  have hm2 : 2 * m = 2 ^ (v + 1) * t := by
    rw [hmul', ← mul_assoc, ← pow_succ']
  have hcardm : m.divisors.card = (v + 1) * t.divisors.card := by
    simpa [hmul'] using card_pow_mul ht' ht0
  have hcard2 : (2 * m).divisors.card = (v + 2) * t.divisors.card := by
    simpa [hm2, add_assoc] using card_pow_mul (v := v + 1) ht' ht0
  have hpow : (-1 : ℤ) ^ m = if v = 0 then -1 else 1 := by
    simpa [hmul'] using neg_one_pow_split ht'
  rw [A000005.anchor m hm, A000005.anchor (2 * m) (by omega), ArithmeticFunction.sigma_zero_apply,
    ArithmeticFunction.sigma_zero_apply, hcardm, hcard2, hpow]
  by_cases h0 : v = 0
  · simp only [h0, if_pos rfl]
    push_cast
    ring
  · simp only [h0, if_neg h0]
    push_cast
    ring

/-- `5*A000005(n+1)-(3+(-1)^(n+1))*A000005(2*(n+1))` -/
theorem A228441.P11972865793923436306.correct :
    A228441.P11972865793923436306.Spec := by
  intro n
  have hm : 1 ≤ n + 1 := by omega
  simp only [A228441.P11972865793923436306.a, SequenceMachineLib.memo_apply]
  rw [show A228441 (n + 1) = roundAway (A228441.P760550334119777794.a n) by simp [A228441]]
  simp only [A228441.P760550334119777794.a, A228441.P760550334119777794.f1,
    SequenceMachineLib.memo_apply]
  rw [sum_summand n, roundAway_int, sign_sum_closed (n + 1) hm, formula_closed (n + 1) hm]

