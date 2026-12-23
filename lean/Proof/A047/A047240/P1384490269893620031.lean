import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[dr(n^6)%5]` -/
theorem A047240.P1384490269893620031.correct : A047240.P1384490269893620031.Spec := by
  unfold P1384490269893620031.Spec
  have hf : ∀ j : ℕ, P1384490269893620031.f1 j =
      if j = 0 then 0 else if j % 3 = 0 then 4 else 1 := by
    intro j
    by_cases hj0 : j = 0
    · subst hj0
      simp [P1384490269893620031.f1, SequenceMachineLib.digitalRoot]
    · rw [if_neg hj0]
      have hjpos : 0 < j := by omega
      have hne : ((j : ℤ) ^ 6) ≠ 0 := pow_ne_zero 6 (by exact_mod_cast hj0)
      have habs : ((j : ℤ) ^ 6).natAbs = j ^ 6 := by simp
      have hpow9 : j ^ 6 % 9 = (j % 9) ^ 6 % 9 := by rw [Nat.pow_mod]
      have hcases9 : j % 9 = 0 ∨ j % 9 = 1 ∨ j % 9 = 2 ∨ j % 9 = 3 ∨ j % 9 = 4 ∨
          j % 9 = 5 ∨ j % 9 = 6 ∨ j % 9 = 7 ∨ j % 9 = 8 := by
        have hlt : j % 9 < 9 := Nat.mod_lt j (by norm_num)
        omega
      unfold P1384490269893620031.f1
      simp only [SequenceMachineLib.memo_apply]
      unfold SequenceMachineLib.digitalRoot
      rw [if_neg hne, habs]
      rcases hcases9 with h | h | h | h | h | h | h | h | h <;>
        rw [h] at hpow9 <;>
        norm_num at hpow9 <;>
        split_ifs <;> omega
  have hfloor : ∀ k : ℕ, ⌊(k : ℚ) / 3⌋ = ((k / 3 : ℕ) : ℤ) := by
    intro k
    have h1 : 3 * (k / 3) ≤ k := by omega
    have h2 : k < 3 * (k / 3 + 1) := by omega
    rw [Int.floor_eq_iff]
    constructor
    · simp only [Int.cast_natCast]
      rw [le_div_iff₀ (by norm_num : (0 : ℚ) < 3)]
      have h1q : ((3 * (k / 3) : ℕ) : ℚ) ≤ ((k : ℕ) : ℚ) := by exact_mod_cast h1
      push_cast at h1q
      linarith
    · simp only [Int.cast_natCast]
      rw [div_lt_iff₀ (by norm_num : (0 : ℚ) < 3)]
      have h2q : ((k : ℕ) : ℚ) < ((3 * (k / 3 + 1) : ℕ) : ℚ) := by exact_mod_cast h2
      push_cast at h2q
      linarith
  have ha_eq : ∀ k, P1384490269893620031.a k =
      ∑ j ∈ Finset.range (k + 1), P1384490269893620031.f1 j := by
    intro k
    simp only [P1384490269893620031.a, SequenceMachineLib.memo_apply]
  have hsum_step : ∀ m, P1384490269893620031.a (m + 3) =
      P1384490269893620031.a m + 6 := by
    intro m
    have htriple : P1384490269893620031.f1 (m + 1) + P1384490269893620031.f1 (m + 2) +
        P1384490269893620031.f1 (m + 3) = 6 := by
      have e1 : m + 1 ≠ 0 := by omega
      have e2 : m + 2 ≠ 0 := by omega
      have e3 : m + 3 ≠ 0 := by omega
      have hm : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by
        have hlt : m % 3 < 3 := Nat.mod_lt m (by norm_num)
        omega
      rcases hm with h | h | h
      · have h1 : (m + 1) % 3 = 1 := by omega
        have h2 : (m + 2) % 3 = 2 := by omega
        have h3 : (m + 3) % 3 = 0 := by omega
        simp [hf (m + 1), hf (m + 2), hf (m + 3), h1, h2, h3, e1, e2, e3]
      · have h1 : (m + 1) % 3 = 2 := by omega
        have h2 : (m + 2) % 3 = 0 := by omega
        have h3 : (m + 3) % 3 = 1 := by omega
        simp [hf (m + 1), hf (m + 2), hf (m + 3), h1, h2, h3, e1, e2, e3]
      · have h1 : (m + 1) % 3 = 0 := by omega
        have h2 : (m + 2) % 3 = 1 := by omega
        have h3 : (m + 3) % 3 = 2 := by omega
        simp [hf (m + 1), hf (m + 2), hf (m + 3), h1, h2, h3, e1, e2, e3]
    rw [ha_eq (m + 3), ha_eq m, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ]
    omega
  have key : ∀ n : ℕ, (P1384490269893620031.a n : ℤ) =
      (n : ℤ) + 3 * ((n / 3 : ℕ) : ℤ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 3
      · interval_cases n <;> simp [ha_eq, hf, Finset.sum_range_succ]
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
        have ihm := ih m (by omega)
        have hdiv : (m + 3) / 3 = m / 3 + 1 := by omega
        rw [hsum_step m, hdiv]
        simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
        rw [ihm]
        ring
  intro n
  rw [key n]
  have hsub : n + 1 - 1 = n := by omega
  simp only [A047240, A047240.P12426326229461583847.a,
    SequenceMachineLib.memo_apply, hsub, hfloor n]
