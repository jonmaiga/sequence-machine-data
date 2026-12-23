import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `2*∑[gcd(2, n)]-3` -/
theorem A047241.P14982790671502636516.correct : A047241.P14982790671502636516.Spec := by
  intro n
  have hf_even : ∀ t : ℕ, P14982790671502636516.f1 (2 * t) = 2 := by
    intro t
    have hdiv2 : 2 ∣ Nat.gcd 2 (2 * t) := Nat.dvd_gcd (dvd_refl 2) ⟨t, rfl⟩
    have hdvd := Nat.gcd_dvd_left 2 (2 * t)
    have hne : Nat.gcd 2 (2 * t) ≠ 0 := by
      intro h0
      rw [h0] at hdvd
      simp at hdvd
    have hle := Nat.le_of_dvd (by norm_num) hdvd
    have hge := Nat.le_of_dvd (by omega) hdiv2
    simp only [P14982790671502636516.f1, SequenceMachineLib.memo_apply]
    omega
  have hf_odd : ∀ t : ℕ, P14982790671502636516.f1 (2 * t + 1) = 1 := by
    intro t
    have hdvdL := Nat.gcd_dvd_left 2 (2 * t + 1)
    have hdvdR := Nat.gcd_dvd_right 2 (2 * t + 1)
    have hne : Nat.gcd 2 (2 * t + 1) ≠ 0 := by
      intro h0
      rw [h0] at hdvdL
      simp at hdvdL
    have hle := Nat.le_of_dvd (by norm_num) hdvdL
    have hne2 : Nat.gcd 2 (2 * t + 1) ≠ 2 := by
      intro h2
      rw [h2] at hdvdR
      obtain ⟨k, hk⟩ := hdvdR
      omega
    simp only [P14982790671502636516.f1, SequenceMachineLib.memo_apply]
    omega
  have hsum : ∀ k : ℕ,
      (∑ j ∈ Finset.range (2 * k + 1), P14982790671502636516.f1 j) = 3 * k + 2 ∧
      (∑ j ∈ Finset.range (2 * k + 2), P14982790671502636516.f1 j) = 3 * k + 3 := by
    intro k
    induction k with
    | zero =>
      constructor
      · simp [Finset.sum_range_succ, hf_even 0]
      · simp [Finset.sum_range_succ, hf_even 0, hf_odd 0]
    | succ k ih =>
      obtain ⟨ih1, ih2⟩ := ih
      have he : P14982790671502636516.f1 (2 * k + 2) = 2 := by
        have h := hf_even (k + 1)
        rwa [show 2 * (k + 1) = 2 * k + 2 by ring] at h
      have h1 : (∑ j ∈ Finset.range (2 * (k + 1) + 1), P14982790671502636516.f1 j) =
          3 * (k + 1) + 2 := by
        rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by ring, Finset.sum_range_succ, ih2, he]
        ring
      have h2 : (∑ j ∈ Finset.range (2 * (k + 1) + 2), P14982790671502636516.f1 j) =
          3 * (k + 1) + 3 := by
        rw [show 2 * (k + 1) + 2 = (2 * (k + 1) + 1) + 1 by ring, Finset.sum_range_succ, h1,
          hf_odd (k + 1)]
      exact ⟨h1, h2⟩
  have ha_form : ∀ k : ℕ,
      P14982790671502636516.a (2 * k) = 6 * (k : ℤ) + 1 ∧
      P14982790671502636516.a (2 * k + 1) = 6 * (k : ℤ) + 3 := by
    intro k
    constructor
    · simp only [P14982790671502636516.a, SequenceMachineLib.memo_apply]
      rw [(hsum k).1]
      push_cast
      ring
    · simp only [P14982790671502636516.a, SequenceMachineLib.memo_apply]
      rw [show 2 * k + 1 + 1 = 2 * k + 2 by ring, (hsum k).2]
      push_cast
      ring
  have hb0 : A047241.P5476610723129142598.a 0 = 1 := by
    simp [A047241.P5476610723129142598.a, SequenceMachineLib.rec_of_lt]
  have hb_rec : ∀ m : ℕ, 1 ≤ m →
      A047241.P5476610723129142598.a m =
        (6 * (m + 1) : ℤ) - A047241.P5476610723129142598.a (m - 1) - 8 := by
    intro m hm
    have hlt : m - 1 < m := by omega
    have hlen : ([1] : List ℤ).length ≤ m := by simpa using hm
    simp only [A047241.P5476610723129142598.a]
    rw [SequenceMachineLib.rec_of_le _ _ hlen]
    simp [hlt]
  have hb_form : ∀ k : ℕ,
      A047241.P5476610723129142598.a (2 * k) = 6 * (k : ℤ) + 1 ∧
      A047241.P5476610723129142598.a (2 * k + 1) = 6 * (k : ℤ) + 3 := by
    intro k
    induction k with
    | zero =>
      constructor
      · simp [hb0]
      · have h1 := hb_rec 1 (by norm_num)
        norm_num [hb0] at h1
        simpa using h1
    | succ k ih =>
      obtain ⟨ih_even, ih_odd⟩ := ih
      have he_next : A047241.P5476610723129142598.a (2 * (k + 1)) =
          6 * ((k + 1 : ℕ) : ℤ) + 1 := by
        have h := hb_rec (2 * (k + 1)) (by omega)
        rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, ih_odd] at h
        rw [h]
        push_cast
        ring
      have ho_next : A047241.P5476610723129142598.a (2 * (k + 1) + 1) =
          6 * ((k + 1 : ℕ) : ℤ) + 3 := by
        have h := hb_rec (2 * (k + 1) + 1) (by omega)
        rw [show 2 * (k + 1) + 1 - 1 = 2 * (k + 1) by omega, he_next] at h
        rw [h]
        push_cast
        ring
      exact ⟨he_next, ho_next⟩
  have hnb : A047241 (n + 1) = A047241.P5476610723129142598.a n := by
    simp [A047241]
  rw [hnb]
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hn : n = 2 * k := by omega
    subst hn
    rw [(ha_form k).1, (hb_form k).1]
  · subst hk
    rw [(ha_form k).2, (hb_form k).2]
