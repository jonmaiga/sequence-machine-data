import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[5-gcd(2, n)]-2` -/
theorem A047383.P9879711564486314385.correct : A047383.P9879711564486314385.Spec := by
  intro n
  have hf_even : ∀ k : ℕ, P9879711564486314385.f1 (2 * k) = 3 := by
    intro k
    have h2dvd : 2 ∣ 2 * k := ⟨k, by ring⟩
    have hgcd : Nat.gcd 2 (2 * k) = 2 := by
      apply dvd_antisymm
      · exact Nat.gcd_dvd_left 2 (2 * k)
      · exact Nat.dvd_gcd (dvd_refl 2) h2dvd
    simp [P9879711564486314385.f1, hgcd]
  have hf_odd : ∀ k : ℕ, P9879711564486314385.f1 (2 * k + 1) = 4 := by
    intro k
    have hdvd : Nat.gcd 2 (2 * k + 1) ∣ 2 := Nat.gcd_dvd_left _ _
    have hdvd2 : Nat.gcd 2 (2 * k + 1) ∣ 2 * k + 1 := Nat.gcd_dvd_right _ _
    have hle : Nat.gcd 2 (2 * k + 1) ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    have hne0 : Nat.gcd 2 (2 * k + 1) ≠ 0 := by
      intro h0
      rw [h0] at hdvd
      obtain ⟨t, ht⟩ := hdvd
      omega
    have hne2 : Nat.gcd 2 (2 * k + 1) ≠ 2 := by
      intro h
      rw [h] at hdvd2
      obtain ⟨t, ht⟩ := hdvd2
      omega
    have hgcd : Nat.gcd 2 (2 * k + 1) = 1 := by omega
    simp [P9879711564486314385.f1, hgcd]
  have ha_succ : ∀ m : ℕ, P9879711564486314385.a (m + 1) =
      P9879711564486314385.a m + P9879711564486314385.f1 (m + 1) := by
    intro m
    have e1 : P9879711564486314385.a (m + 1) =
        (∑ j ∈ Finset.range (m + 1 + 1), P9879711564486314385.f1 j) - 2 := by
      simp [P9879711564486314385.a]
    have e2 : P9879711564486314385.a m =
        (∑ j ∈ Finset.range (m + 1), P9879711564486314385.f1 j) - 2 := by
      simp [P9879711564486314385.a]
    rw [e1, e2, Finset.sum_range_succ]
    ring
  have hA_even : ∀ k : ℕ, A047383 (2 * k + 1) = 7 * (k : ℤ) + 1 := by
    intro k
    simp only [A047383, A047383.P13166064916328592741.a,
      SequenceMachineLib.memo_apply]
    have e : 2 * k + 1 - 1 = 2 * k := by omega
    rw [e, Int.ceil_eq_iff]
    refine ⟨?_, ?_⟩ <;> push_cast <;> linarith
  have hA_odd : ∀ k : ℕ, A047383 (2 * k + 2) = 7 * (k : ℤ) + 5 := by
    intro k
    simp only [A047383, A047383.P13166064916328592741.a,
      SequenceMachineLib.memo_apply]
    have e : 2 * k + 2 - 1 = 2 * k + 1 := by omega
    rw [e, Int.ceil_eq_iff]
    refine ⟨?_, ?_⟩ <;> push_cast <;> linarith
  have key : ∀ k : ℕ, P9879711564486314385.a (2 * k) = 7 * (k : ℤ) + 1 ∧
      P9879711564486314385.a (2 * k + 1) = 7 * (k : ℤ) + 5 := by
    intro k
    induction k with
    | zero =>
      have hf0 : P9879711564486314385.f1 0 = 3 := by simpa using hf_even 0
      have hf1 : P9879711564486314385.f1 1 = 4 := by simpa using hf_odd 0
      have ha0 : P9879711564486314385.a 0 = 1 := by
        simp [P9879711564486314385.a, hf0]
      have ha1 : P9879711564486314385.a 1 = 5 := by
        have h := ha_succ 0
        simpa [ha0, hf1] using h
      constructor
      · simpa using ha0
      · simpa using ha1
    | succ k ih =>
      obtain ⟨ih1, ih2⟩ := ih
      have ha2 : P9879711564486314385.a (2 * k + 2) =
          7 * ((k + 1 : ℕ) : ℤ) + 1 := by
        have e : 2 * k + 2 = (2 * k + 1) + 1 := by ring
        have ef : P9879711564486314385.f1 ((2 * k + 1) + 1) = 3 := by
          have h := hf_even (k + 1)
          have e2 : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
          rw [e2] at h
          exact h
        rw [e, ha_succ, ih2, ef]
        push_cast
        ring
      have ha3 : P9879711564486314385.a (2 * k + 3) =
          7 * ((k + 1 : ℕ) : ℤ) + 5 := by
        have e : 2 * k + 3 = (2 * k + 2) + 1 := by ring
        have ef : P9879711564486314385.f1 ((2 * k + 2) + 1) = 4 := by
          have h := hf_odd (k + 1)
          have e2 : 2 * (k + 1) + 1 = (2 * k + 2) + 1 := by ring
          rw [e2] at h
          exact h
        rw [e, ha_succ, ha2, ef]
        push_cast
        ring
      constructor
      · have e : 2 * (k + 1) = 2 * k + 2 := by ring
        rw [e]
        exact ha2
      · have e : 2 * (k + 1) + 1 = 2 * k + 3 := by ring
        rw [e]
        exact ha3
  rcases Nat.even_or_odd n with hn | hn
  · obtain ⟨k, hk⟩ := hn
    have e : n = 2 * k := by omega
    subst e
    rw [(key k).1, hA_even k]
  · obtain ⟨k, hk⟩ := hn
    subst hk
    rw [(key k).2, hA_odd k]
