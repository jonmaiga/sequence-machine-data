import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `eq[0, val(n²+3-n, 5)]` -/
theorem A047220.P12963186657010967316.correct : A047220.P12963186657010967316.Spec := by
  intro n
  have hle_nat : ∀ j : ℕ, j ≤ j ^ 2 + 3 := by
    intro j
    have h : (j : ℤ) ≤ ((j ^ 2 + 3 : ℕ) : ℤ) := by
      push_cast
      nlinarith [sq_nonneg ((j : ℤ) - 1), Int.natCast_nonneg j]
    exact_mod_cast h
  have hlt_nat : ∀ j : ℕ, j < j ^ 2 + 3 := by
    intro j
    have h : (j : ℤ) < ((j ^ 2 + 3 : ℕ) : ℤ) := by
      push_cast
      nlinarith [sq_nonneg ((j : ℤ) - 1), Int.natCast_nonneg j]
    exact_mod_cast h
  have hL : ∀ j : ℕ, ((j ^ 2 : ℤ) + (3 - (j : ℤ))).toNat = j ^ 2 + 3 - j := by
    intro j
    have hcast : (((j ^ 2 + 3 - j : ℕ)) : ℤ) = (j ^ 2 : ℤ) + (3 - (j : ℤ)) := by
      rw [Nat.cast_sub (hle_nat j)]
      push_cast
      ring
    rw [← hcast, Int.toNat_natCast]
  have hv0 : ∀ l : ℕ, ¬ 5 ∣ l → SequenceMachineLib.valuation l 5 = 0 := by
    intro l hl
    unfold SequenceMachineLib.valuation
    simp [hl]
  have hv_pos : ∀ l : ℕ, 0 < l → 5 ∣ l → 0 < SequenceMachineLib.valuation l 5 := by
    intro l hl0 hld
    unfold SequenceMachineLib.valuation
    rw [dif_pos ⟨by norm_num, hl0, hld⟩]
    omega
  have hf1 : ∀ j : ℕ, P12963186657010967316.f1 j = 0 := by
    intro j
    simp [P12963186657010967316.f1]
  have hf2 : ∀ j : ℕ, P12963186657010967316.f2 j = SequenceMachineLib.valuation (j ^ 2 + 3 - j) 5 := by
    intro j
    simp only [P12963186657010967316.f2, SequenceMachineLib.memo_apply, hL j]
  have hdiv : ∀ j : ℕ, 5 ∣ (j ^ 2 + 3 - j) ↔ j % 5 = 2 ∨ j % 5 = 4 := by
    intro j
    have hsum : (j ^ 2 + 3 - j) + j = j ^ 2 + 3 := by
      have hle := hle_nat j
      omega
    have hsq : (j ^ 2) % 5 = ((j % 5) ^ 2) % 5 := by rw [Nat.pow_mod]
    have hlt5 : j % 5 < 5 := Nat.mod_lt j (by norm_num)
    have hcases : j % 5 = 0 ∨ j % 5 = 1 ∨ j % 5 = 2 ∨ j % 5 = 3 ∨ j % 5 = 4 := by omega
    rw [Nat.dvd_iff_mod_eq_zero]
    rcases hcases with hj | hj | hj | hj | hj <;> rw [hj] at hsq <;> norm_num at hsq <;> omega
  have hP : ∀ j : ℕ, (P12963186657010967316.f1 j = P12963186657010967316.f2 j) ↔ (j % 5 = 0 ∨ j % 5 = 1 ∨ j % 5 = 3) := by
    intro j
    rw [hf1 j, hf2 j]
    constructor
    · intro h
      by_contra hbad
      have hlt5 : j % 5 < 5 := Nat.mod_lt j (by norm_num)
      have hdvd : 5 ∣ (j ^ 2 + 3 - j) := (hdiv j).mpr (by omega)
      have hposl : 0 < j ^ 2 + 3 - j := by
        have hlt := hlt_nat j
        omega
      have hpos := hv_pos _ hposl hdvd
      omega
    · intro hg
      have hndvd : ¬ 5 ∣ (j ^ 2 + 3 - j) := by
        rw [hdiv]
        omega
      exact (hv0 _ hndvd).symm
  have hcountP : ∀ m : ℕ, Nat.count (fun j => P12963186657010967316.f1 j = P12963186657010967316.f2 j) m = 3 * (m / 5) + (m % 5) - ((m % 5) / 3) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      split_ifs with hif
      · have hm := (hP m).mp hif
        omega
      · have hm : ¬ (m % 5 = 0 ∨ m % 5 = 1 ∨ m % 5 = 3) := fun hg => hif ((hP m).mpr hg)
        omega
  set t := 5 * (n / 3) + (n % 3) + (n % 3) / 2 with ht
  have ht_good : t % 5 = 0 ∨ t % 5 = 1 ∨ t % 5 = 3 := by
    rw [ht]
    have hlt3 : n % 3 < 3 := Nat.mod_lt n (by norm_num)
    have hcases : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases hcases with hn | hn | hn <;> omega
  have ht_count : Nat.count (fun j => P12963186657010967316.f1 j = P12963186657010967316.f2 j) t = n := by
    rw [hcountP, ht]
    have hlt3 : n % 3 < 3 := Nat.mod_lt n (by norm_num)
    have hcases : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases hcases with hn | hn | hn <;> omega
  have hnthP : Nat.nth (fun j => P12963186657010967316.f1 j = P12963186657010967316.f2 j) n = t := by
    have hnth_count : Nat.nth (fun j => P12963186657010967316.f1 j = P12963186657010967316.f2 j) (Nat.count (fun j => P12963186657010967316.f1 j = P12963186657010967316.f2 j) t) = t := Nat.nth_count ((hP t).mpr ht_good)
    rw [ht_count] at hnth_count
    exact hnth_count
  have hstep : ∀ k : ℕ, 4 ≤ k → A047220.P4379332822883347461.a k = A047220.P4379332822883347461.a (k - 1) + A047220.P4379332822883347461.a (k - 3) - A047220.P4379332822883347461.a (k - 4) := by
    intro k hk
    have hlen : ([0, 1, 3, 5] : List ℤ).length ≤ k := by simpa using hk
    have h1 : k - 1 < k := by omega
    have h3 : k - 3 < k := by omega
    have h4 : k - 4 < k := by omega
    simp only [A047220.P4379332822883347461.a]
    rw [SequenceMachineLib.rec_of_le _ _ hlen]
    dsimp only
    rw [if_pos h1, if_pos h3, if_pos h4]
  have hrec : ∀ k : ℕ, A047220.P4379332822883347461.a k = ((5 * (k / 3) + (k % 3) + (k % 3) / 2 : ℕ) : ℤ) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 4
      · interval_cases k <;> simp [A047220.P4379332822883347461.a, SequenceMachineLib.rec_of_lt]
      · have hk4 : 4 ≤ k := by omega
        rw [hstep k hk4, ih (k - 1) (by omega), ih (k - 3) (by omega), ih (k - 4) (by omega)]
        omega
  have ha : P12963186657010967316.a n = t := by
    simp only [P12963186657010967316.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    exact hnthP
  rw [ha]
  simp only [A047220, Nat.add_sub_cancel]
  have hr := hrec n
  rw [← ht] at hr
  exact hr.symm
