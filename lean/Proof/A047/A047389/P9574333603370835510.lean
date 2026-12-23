import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[gcd(2, n)²+1]-2` -/
theorem A047389.P9574333603370835510.correct : A047389.P9574333603370835510.Spec := by
  have hgcd_even : ∀ k : ℕ, Nat.gcd 2 (2 * k) = 2 := by
    intro k
    apply Nat.dvd_antisymm
    · exact Nat.gcd_dvd_left 2 (2 * k)
    · exact Nat.dvd_gcd (dvd_refl 2) ⟨k, rfl⟩
  have hgcd_odd : ∀ k : ℕ, Nat.gcd 2 (2 * k + 1) = 1 := by
    intro k
    have hdvd2 : Nat.gcd 2 (2 * k + 1) ∣ 2 := Nat.gcd_dvd_left 2 (2 * k + 1)
    have hdvdj : Nat.gcd 2 (2 * k + 1) ∣ 2 * k + 1 := Nat.gcd_dvd_right 2 (2 * k + 1)
    have hle : Nat.gcd 2 (2 * k + 1) ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd2
    have hne0 : Nat.gcd 2 (2 * k + 1) ≠ 0 := by
      intro hzero
      rw [hzero] at hdvd2
      simp at hdvd2
    have hne2 : Nat.gcd 2 (2 * k + 1) ≠ 2 := by
      intro htwo
      rw [htwo] at hdvdj
      obtain ⟨t, ht⟩ := hdvdj
      omega
    omega
  have hf_even : ∀ k : ℕ, P9574333603370835510.f1 (2 * k) = 5 := by
    intro k
    simp only [P9574333603370835510.f1, SequenceMachineLib.memo_apply, hgcd_even k]
    norm_num
  have hf_odd : ∀ k : ℕ, P9574333603370835510.f1 (2 * k + 1) = 2 := by
    intro k
    simp only [P9574333603370835510.f1, SequenceMachineLib.memo_apply, hgcd_odd k]
    norm_num
  have hf0 : P9574333603370835510.f1 0 = 5 := by
    simpa using hf_even 0
  have hf1 : P9574333603370835510.f1 1 = 2 := by
    simpa using hf_odd 0
  have hstepL : ∀ m : ℕ, P9574333603370835510.a (m + 1) =
      P9574333603370835510.a m + (P9574333603370835510.f1 (m + 1) : ℤ) := by
    intro m
    simp only [P9574333603370835510.a, SequenceMachineLib.memo_apply]
    rw [Finset.sum_range_succ]
    push_cast
    ring
  have ha0 : P9574333603370835510.a 0 = 3 := by
    simp [P9574333603370835510.a, hf0]
  have ha1 : P9574333603370835510.a 1 = 5 := by
    have h := hstepL 0
    simpa [ha0, hf1] using h
  have hL : ∀ k : ℕ, P9574333603370835510.a (2 * k) = 7 * (k : ℤ) + 3 ∧
      P9574333603370835510.a (2 * k + 1) = 7 * (k : ℤ) + 5 := by
    intro k
    induction k with
    | zero =>
      constructor
      · simpa using ha0
      · simpa using ha1
    | succ k ih =>
      have heven : P9574333603370835510.a (2 * (k + 1)) =
          7 * ((k + 1 : ℕ) : ℤ) + 3 := by
        have h := hstepL (2 * k + 1)
        rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring] at h
        rw [h, ih.2, hf_even (k + 1)]
        push_cast
        ring
      have hodd : P9574333603370835510.a (2 * (k + 1) + 1) =
          7 * ((k + 1 : ℕ) : ℤ) + 5 := by
        have h := hstepL (2 * (k + 1))
        rw [h, heven, hf_odd (k + 1)]
        push_cast
        ring
      exact ⟨heven, hodd⟩
  have hB0 : A047389.P16483093251833599779.a 0 = 3 := by
    simp only [A047389.P16483093251833599779.a]
    rw [SequenceMachineLib.rec_of_lt _ _
      (show (0 : ℕ) < [(3 : ℤ)].length by simp)]
    simp
  have hB : ∀ n : ℕ, 1 ≤ n →
      A047389.P16483093251833599779.a n =
      (7 * (n + 1) : ℤ) - A047389.P16483093251833599779.a (n - 1) - 6 := by
    intro n hn
    have hlen : [(3 : ℤ)].length ≤ n := by simpa using hn
    simp only [A047389.P16483093251833599779.a]
    rw [SequenceMachineLib.rec_of_le _ _ hlen]
    simp only [if_pos (show n - 1 < n by omega)]
  have hB1 : A047389.P16483093251833599779.a 1 = 5 := by
    have h := hB 1 (by omega)
    simpa [hB0] using h
  have hBpair : ∀ k : ℕ, A047389.P16483093251833599779.a (2 * k) =
      7 * (k : ℤ) + 3 ∧
      A047389.P16483093251833599779.a (2 * k + 1) = 7 * (k : ℤ) + 5 := by
    intro k
    induction k with
    | zero =>
      constructor
      · simpa using hB0
      · simpa using hB1
    | succ k ih =>
      have heven : A047389.P16483093251833599779.a (2 * (k + 1)) =
          7 * ((k + 1 : ℕ) : ℤ) + 3 := by
        have h := hB (2 * (k + 1)) (by omega)
        rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, ih.2] at h
        rw [h]
        push_cast
        ring
      have hodd : A047389.P16483093251833599779.a (2 * (k + 1) + 1) =
          7 * ((k + 1 : ℕ) : ℤ) + 5 := by
        have h := hB (2 * (k + 1) + 1) (by omega)
        rw [show 2 * (k + 1) + 1 - 1 = 2 * (k + 1) by omega, heven] at h
        rw [h]
        push_cast
        ring
      exact ⟨heven, hodd⟩
  intro n
  have hR : A047389 (n + 1) =
      A047389.P16483093251833599779.a n := by
    simp [A047389]
  rw [hR]
  obtain ⟨k, rfl | rfl⟩ : ∃ k : ℕ, n = 2 * k ∨ n = 2 * k + 1 := ⟨n / 2, by omega⟩
  · rw [(hL k).1, (hBpair k).1]
  · rw [(hL k).2, (hBpair k).2]
