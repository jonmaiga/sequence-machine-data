import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[floor(ratio[gcd(3, n)])]+n` -/
theorem A047277.P8283486310638416.correct : A047277.P8283486310638416.Spec := by
  intro n
  have hg0 : ∀ m : ℕ, Nat.gcd 3 (3 * m) = 3 := by
    intro m
    rw [Nat.gcd_rec]
    have hm : (3 * m) % 3 = 0 := by omega
    rw [hm]
    simp
  have hg1 : ∀ m : ℕ, Nat.gcd 3 (3 * m + 1) = 1 := by
    intro m
    rw [Nat.gcd_rec]
    have hm : (3 * m + 1) % 3 = 1 := by omega
    rw [hm]
    decide
  have hg2 : ∀ m : ℕ, Nat.gcd 3 (3 * m + 2) = 1 := by
    intro m
    rw [Nat.gcd_rec]
    have hm : (3 * m + 2) % 3 = 2 := by omega
    rw [hm]
    decide
  have hfA : ∀ m : ℕ, P8283486310638416.f1 (3 * m) = 0 := by
    intro m
    simp only [P8283486310638416.f1, P8283486310638416.f2,
      SequenceMachineLib.memo_apply, hg0 m, hg1 m]
    norm_num
  have hfB : ∀ m : ℕ, P8283486310638416.f1 (3 * m + 1) = 1 := by
    intro m
    have e : 3 * m + 1 + 1 = 3 * m + 2 := by ring
    simp only [P8283486310638416.f1, P8283486310638416.f2,
      SequenceMachineLib.memo_apply, e, hg1 m, hg2 m]
    norm_num
  have hfC : ∀ m : ℕ, P8283486310638416.f1 (3 * m + 2) = 3 := by
    intro m
    have e : 3 * m + 2 + 1 = 3 * (m + 1) := by ring
    simp only [P8283486310638416.f1, P8283486310638416.f2,
      SequenceMachineLib.memo_apply, e, hg2 m, hg0 (m + 1)]
    norm_num
  have hf_0 : P8283486310638416.f1 0 = 0 := by simpa using hfA 0
  have hf_1 : P8283486310638416.f1 1 = 1 := by simpa using hfB 0
  have hf_2 : P8283486310638416.f1 2 = 3 := by simpa using hfC 0
  have hf_3 : P8283486310638416.f1 3 = 0 := by simpa using hfA 1
  have hf_per : ∀ k : ℕ, P8283486310638416.f1 (k + 3) = P8283486310638416.f1 k := by
    intro k
    have hm : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by
      have hlt : k % 3 < 3 := Nat.mod_lt k (by norm_num)
      omega
    rcases hm with hm | hm | hm
    · obtain ⟨m, rfl⟩ : ∃ m, k = 3 * m := ⟨k / 3, by omega⟩
      rw [show 3 * m + 3 = 3 * (m + 1) by ring, hfA (m + 1), hfA m]
    · obtain ⟨m, rfl⟩ : ∃ m, k = 3 * m + 1 := ⟨k / 3, by omega⟩
      rw [show 3 * m + 1 + 3 = 3 * (m + 1) + 1 by ring, hfB (m + 1), hfB m]
    · obtain ⟨m, rfl⟩ : ∃ m, k = 3 * m + 2 := ⟨k / 3, by omega⟩
      rw [show 3 * m + 2 + 3 = 3 * (m + 1) + 2 by ring, hfC (m + 1), hfC m]
  have ha_step : ∀ m : ℕ, P8283486310638416.a (m + 1) =
      P8283486310638416.a m + P8283486310638416.f1 (m + 1) + 1 := by
    intro m
    simp only [P8283486310638416.a, SequenceMachineLib.memo_apply]
    rw [Finset.sum_range_succ]
    push_cast
    ring
  have ha_rec : ∀ n : ℕ, 4 ≤ n → P8283486310638416.a n =
      P8283486310638416.a (n - 1) + P8283486310638416.a (n - 3) -
        P8283486310638416.a (n - 4) := by
    intro n hn
    have hs1 : P8283486310638416.a n =
        P8283486310638416.a (n - 1) + P8283486310638416.f1 n + 1 := by
      have h := ha_step (n - 1)
      rw [show n - 1 + 1 = n by omega] at h
      exact h
    have hs2 : P8283486310638416.a (n - 3) =
        P8283486310638416.a (n - 4) + P8283486310638416.f1 (n - 3) + 1 := by
      have h := ha_step (n - 4)
      rw [show n - 4 + 1 = n - 3 by omega] at h
      exact h
    have hp : P8283486310638416.f1 n = P8283486310638416.f1 (n - 3) := by
      have h := hf_per (n - 3)
      rw [show n - 3 + 3 = n by omega] at h
      exact h
    rw [hs1, hs2, hp]
    ring
  have hb0 : P1341365108916588062.a 0 = 0 := by
    simp only [P1341365108916588062.a]
    rw [SequenceMachineLib.rec_of_lt _ _
      (show (0 : ℕ) < ([0, 2, 6, 7] : List ℤ).length by decide)]
    decide
  have hb1 : P1341365108916588062.a 1 = 2 := by
    simp only [P1341365108916588062.a]
    rw [SequenceMachineLib.rec_of_lt _ _
      (show (1 : ℕ) < ([0, 2, 6, 7] : List ℤ).length by decide)]
    decide
  have hb2 : P1341365108916588062.a 2 = 6 := by
    simp only [P1341365108916588062.a]
    rw [SequenceMachineLib.rec_of_lt _ _
      (show (2 : ℕ) < ([0, 2, 6, 7] : List ℤ).length by decide)]
    decide
  have hb3 : P1341365108916588062.a 3 = 7 := by
    simp only [P1341365108916588062.a]
    rw [SequenceMachineLib.rec_of_lt _ _
      (show (3 : ℕ) < ([0, 2, 6, 7] : List ℤ).length by decide)]
    decide
  have hb_rec : ∀ n : ℕ, 4 ≤ n → P1341365108916588062.a n =
      P1341365108916588062.a (n - 1) + P1341365108916588062.a (n - 3) -
        P1341365108916588062.a (n - 4) := by
    intro n hn
    have hlen : ([0, 2, 6, 7] : List ℤ).length ≤ n := by
      have h4 : ([0, 2, 6, 7] : List ℤ).length = 4 := rfl
      omega
    simp only [P1341365108916588062.a]
    rw [SequenceMachineLib.rec_of_le _ _ hlen]
    simp [show n - 1 < n by omega, show n - 3 < n by omega,
      show n - 4 < n by omega]
  have ha0 : P8283486310638416.a 0 = 0 := by
    simp only [P8283486310638416.a, SequenceMachineLib.memo_apply]
    norm_num [Finset.sum_range_succ, hf_0]
  have ha1 : P8283486310638416.a 1 = 2 := by
    simp only [P8283486310638416.a, SequenceMachineLib.memo_apply]
    norm_num [Finset.sum_range_succ, hf_0, hf_1]
  have ha2 : P8283486310638416.a 2 = 6 := by
    simp only [P8283486310638416.a, SequenceMachineLib.memo_apply]
    norm_num [Finset.sum_range_succ, hf_0, hf_1, hf_2]
  have ha3 : P8283486310638416.a 3 = 7 := by
    simp only [P8283486310638416.a, SequenceMachineLib.memo_apply]
    norm_num [Finset.sum_range_succ, hf_0, hf_1, hf_2, hf_3]
  have key : ∀ n : ℕ, P8283486310638416.a n = P1341365108916588062.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 4
      · interval_cases n
        · rw [ha0, hb0]
        · rw [ha1, hb1]
        · rw [ha2, hb2]
        · rw [ha3, hb3]
      · have hn4 : 4 ≤ n := by omega
        rw [ha_rec n hn4, hb_rec n hn4, ih (n - 1) (by omega),
          ih (n - 3) (by omega), ih (n - 4) (by omega)]
  rw [key n]
  simp only [A047277]
  rw [show n + 1 - 1 = n by omega]
