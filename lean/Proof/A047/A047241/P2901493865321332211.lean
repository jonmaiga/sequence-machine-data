import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[2^a(∑[(-1)^n])]` with `a(0)=1` -/
theorem A047241.P2901493865321332211.correct : A047241.P2901493865321332211.Spec := by
  have hpow2 : ∀ k : ℕ, (-1 : ℤ) ^ (k + 2) = (-1) ^ k := by
    intro k
    rw [pow_add]
    norm_num
  have hS : ∀ m : ℕ, (∑ j ∈ Finset.range (m + 1), P2901493865321332211.f2 j) =
      if m % 2 = 0 then (1 : ℤ) else 0 := by
    intro m
    refine Nat.strong_induction_on m ?_
    intro m ih
    by_cases hm0 : m = 0
    · subst hm0
      simp [P2901493865321332211.f2]
    by_cases hm1 : m = 1
    · subst hm1
      simp [Finset.sum_range_succ, P2901493865321332211.f2]
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
    have ih_m := ih k (by omega)
    have hmod : (k + 2) % 2 = k % 2 := by omega
    have hsum : (∑ j ∈ Finset.range (k + 2 + 1), P2901493865321332211.f2 j) =
        (∑ j ∈ Finset.range (k + 1), P2901493865321332211.f2 j) +
          (P2901493865321332211.f2 (k + 1) + P2901493865321332211.f2 (k + 2)) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      ring
    have hpair : P2901493865321332211.f2 (k + 1) + P2901493865321332211.f2 (k + 2) = 0 := by
      simp only [P2901493865321332211.f2, SequenceMachineLib.memo_apply]
      have h1 : (-1 : ℤ) ^ (k + 1) = -((-1) ^ k) := by
        rw [pow_succ]
        ring
      rw [h1, hpow2 k]
      simp
    rw [hsum, hpair, add_zero, ih_m, hmod]
  have hS_toNat : ∀ m : ℕ,
      (∑ j ∈ Finset.range (m + 1), P2901493865321332211.f2 j).toNat =
        if m % 2 = 0 then 1 else 0 := by
    intro m
    rw [hS m]
    by_cases hm : m % 2 = 0
    · simp [hm]
    · simp [hm]
  have hf1_zero : P2901493865321332211.f1 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [(1 : ℕ)]
      (fun n g => 2 ^ g (∑ j ∈ Finset.range (n + 1), P2901493865321332211.f2 j).toNat)
      (show (0 : ℕ) < [(1 : ℕ)].length by simp)
    simpa [P2901493865321332211.f1] using h
  have hf1_rec : ∀ n : ℕ, 1 ≤ n → P2901493865321332211.f1 n =
      2 ^ (if (∑ j ∈ Finset.range (n + 1), P2901493865321332211.f2 j).toNat < n then
        P2901493865321332211.f1 (∑ j ∈ Finset.range (n + 1), P2901493865321332211.f2 j).toNat
        else 0) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le [(1 : ℕ)]
      (fun n g => 2 ^ g (∑ j ∈ Finset.range (n + 1), P2901493865321332211.f2 j).toNat)
      (show [(1 : ℕ)].length ≤ n by simpa using hn)
    simpa [P2901493865321332211.f1] using h
  have hf1_one : P2901493865321332211.f1 1 = 2 := by
    rw [hf1_rec 1 (by norm_num)]
    have hs : (∑ j ∈ Finset.range (1 + 1), P2901493865321332211.f2 j).toNat = 0 := by
      simp [hS_toNat 1]
    simp [hs, hf1_zero]
  have hf1_exp : ∀ n : ℕ, P2901493865321332211.f1 n =
      if n = 0 then 1 else if n % 2 = 1 then 2 else 4 := by
    intro n
    by_cases hn0 : n = 0
    · subst hn0
      simp [hf1_zero]
    have hn1 : 1 ≤ n := by omega
    rw [hf1_rec n hn1]
    by_cases hpar : n % 2 = 0
    · have hs : (∑ j ∈ Finset.range (n + 1), P2901493865321332211.f2 j).toNat = 1 := by
        simp [hS_toNat n, hpar]
      have hlt : 1 < n := by omega
      have hne1 : n % 2 ≠ 1 := by omega
      simp [hs, hlt, hf1_one, hn0, hne1]
    · have hmod1 : n % 2 = 1 := by omega
      have hs : (∑ j ∈ Finset.range (n + 1), P2901493865321332211.f2 j).toNat = 0 := by
        simp [hS_toNat n, hpar]
      have hlt : 0 < n := by omega
      simp [hs, hlt, hf1_zero, hn0, hmod1]
  have hf_pair : ∀ m : ℕ,
      P2901493865321332211.f1 (m + 1) + P2901493865321332211.f1 (m + 2) = 6 := by
    intro m
    rw [hf1_exp (m + 1), hf1_exp (m + 2)]
    by_cases hm : m % 2 = 0
    · have h1 : (m + 1) % 2 = 1 := by omega
      have h2ne : (m + 2) % 2 ≠ 1 := by omega
      have nz1 : m + 1 ≠ 0 := by omega
      have nz2 : m + 2 ≠ 0 := by omega
      rw [if_neg nz1, if_pos h1, if_neg nz2, if_neg h2ne]
    · have h10 : (m + 1) % 2 ≠ 1 := by omega
      have h2 : (m + 2) % 2 = 1 := by omega
      have nz1 : m + 1 ≠ 0 := by omega
      have nz2 : m + 2 ≠ 0 := by omega
      rw [if_neg nz1, if_neg h10, if_neg nz2, if_pos h2]
  have ha_zero : P2901493865321332211.a 0 = 1 := by
    simp [P2901493865321332211.a, hf1_zero]
  have ha_one : P2901493865321332211.a 1 = 3 := by
    simp [P2901493865321332211.a, Finset.sum_range_succ, hf1_zero, hf1_one]
  have ha_two : ∀ m : ℕ, P2901493865321332211.a (m + 2) = P2901493865321332211.a m + 6 := by
    intro m
    have hpair := hf_pair m
    have hexp : (∑ j ∈ Finset.range (m + 2 + 1), P2901493865321332211.f1 j) =
        (∑ j ∈ Finset.range (m + 1), P2901493865321332211.f1 j) +
          (P2901493865321332211.f1 (m + 1) + P2901493865321332211.f1 (m + 2)) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      ring
    simp only [P2901493865321332211.a, SequenceMachineLib.memo_apply]
    rw [hexp, hpair]
  have hb_zero : A047241.P5476610723129142598.a 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [(1 : ℤ)]
      (fun n a => (6 * (n + 1) : ℤ) - a (n - 1) - 8)
      (show (0 : ℕ) < [(1 : ℤ)].length by simp)
    simpa [A047241.P5476610723129142598.a] using h
  have hb_rec : ∀ n : ℕ, 1 ≤ n → A047241.P5476610723129142598.a n =
      (6 * (n + 1) : ℤ) - A047241.P5476610723129142598.a (n - 1) - 8 := by
    intro n hn
    have hlt : n - 1 < n := by omega
    have h := SequenceMachineLib.rec_of_le [(1 : ℤ)]
      (fun n a => (6 * (n + 1) : ℤ) - a (n - 1) - 8)
      (show [(1 : ℤ)].length ≤ n by simpa using hn)
    simpa [A047241.P5476610723129142598.a, hlt] using h
  have hb_one : A047241.P5476610723129142598.a 1 = 3 := by
    rw [hb_rec 1 (by norm_num)]
    norm_num [hb_zero]
  have hb_two : ∀ m : ℕ, A047241.P5476610723129142598.a (m + 2) =
      A047241.P5476610723129142598.a m + 6 := by
    intro m
    have h1 := hb_rec (m + 2) (by omega)
    have h2 := hb_rec (m + 1) (by omega)
    have e1 : m + 2 - 1 = m + 1 := by omega
    have e2 : m + 1 - 1 = m := by omega
    rw [e1] at h1
    rw [e2] at h2
    rw [h1, h2]
    push_cast
    ring
  have hmain : ∀ n : ℕ, (P2901493865321332211.a n : ℤ) =
      A047241.P5476610723129142598.a n := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n ih
    by_cases hn0 : n = 0
    · subst hn0
      simp [ha_zero, hb_zero]
    by_cases hn1 : n = 1
    · subst hn1
      rw [ha_one, hb_one]
      norm_num
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    have ihm := ih k (by omega)
    rw [ha_two k, hb_two k]
    push_cast
    rw [ihm]
  intro n
  have hn : n + 1 - 1 = n := by omega
  simp only [A047241, hn]
  exact hmain n
