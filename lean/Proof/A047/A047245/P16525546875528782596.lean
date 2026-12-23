import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[(char[lcm(3, n+1)]+1)²]` -/
theorem A047245.P16525546875528782596.correct : A047245.P16525546875528782596.Spec := by
  intro n
  classical
  have hiff : ∀ m : ℕ, (∃ j, P16525546875528782596.f2 j = m) ↔ (3 ∣ m ∧ m ≠ 0) := by
    intro m
    constructor
    · rintro ⟨j, rfl⟩
      show 3 ∣ Nat.lcm 3 (j + 1) ∧ Nat.lcm 3 (j + 1) ≠ 0
      refine ⟨Nat.dvd_lcm_left 3 (j + 1), ?_⟩
      have hmul := Nat.gcd_mul_lcm 3 (j + 1)
      intro h0
      rw [h0, mul_zero] at hmul
      omega
    · rintro ⟨hm, hm0⟩
      obtain ⟨k, rfl⟩ := hm
      have hk : k ≠ 0 := by omega
      refine ⟨3 * k - 1, ?_⟩
      show Nat.lcm 3 ((3 * k - 1) + 1) = 3 * k
      have hadd : 3 * k - 1 + 1 = 3 * k := by omega
      rw [hadd]
      have hgcd : Nat.gcd 3 (3 * k) = 3 := by
        apply Nat.dvd_antisymm
        · exact Nat.gcd_dvd_left 3 (3 * k)
        · exact Nat.dvd_gcd_iff.mpr ⟨dvd_rfl, ⟨k, rfl⟩⟩
      have hmul := Nat.gcd_mul_lcm 3 (3 * k)
      rw [hgcd] at hmul
      omega
  have hf1 : ∀ m : ℕ, P16525546875528782596.f1 m =
      if 3 ∣ m ∧ m ≠ 0 then 4 else 1 := by
    intro m
    show ((if ∃ j, P16525546875528782596.f2 j = m then (1 : ℕ) else 0) + 1) ^ 2 =
      if 3 ∣ m ∧ m ≠ 0 then 4 else 1
    by_cases he : ∃ j, P16525546875528782596.f2 j = m
    · have hd := (hiff m).mp he
      rw [if_pos he, if_pos hd]; norm_num
    · have hd : ¬ (3 ∣ m ∧ m ≠ 0) := fun hh => he ((hiff m).mpr hh)
      rw [if_neg he, if_neg hd]; norm_num
  have hnat : ∀ k : ℕ, P16525546875528782596.a k = 3 * (k / 3) + (k + 1) := by
    intro k
    induction k with
    | zero =>
      show (∑ j ∈ Finset.range (0 + 1), P16525546875528782596.f1 j) =
        3 * (0 / 3) + (0 + 1)
      simp [hf1 0]
    | succ k ih =>
      have hsum : P16525546875528782596.a (k + 1) =
          P16525546875528782596.a k + P16525546875528782596.f1 (k + 1) := by
        show (∑ j ∈ Finset.range (k + 1 + 1), P16525546875528782596.f1 j) =
          (∑ j ∈ Finset.range (k + 1), P16525546875528782596.f1 j) +
            P16525546875528782596.f1 (k + 1)
        rw [Finset.sum_range_succ]
      rw [hsum, ih, hf1 (k + 1)]
      by_cases hdvd : 3 ∣ k + 1
      · have hk0 : k + 1 ≠ 0 := by omega
        rw [if_pos ⟨hdvd, hk0⟩]; omega
      · have hnc : ¬ (3 ∣ k + 1 ∧ k + 1 ≠ 0) := fun hh => hdvd hh.1
        rw [if_neg hnc]; omega
  have hfloor : ⌊(n : ℚ) / 3⌋ = ((n / 3 : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff]
    have h1 : 3 * (n / 3) ≤ n := by omega
    have h2 : n < 3 * (n / 3 + 1) := by omega
    have h1q : ((n / 3 : ℕ) : ℚ) ≤ (n : ℚ) / 3 := by
      have hh : ((3 * (n / 3) : ℕ) : ℚ) ≤ (n : ℚ) := by exact_mod_cast h1
      push_cast at hh
      linarith
    have h2q : (n : ℚ) / 3 < ((n / 3 : ℕ) : ℚ) + 1 := by
      have hh : (n : ℚ) < ((3 * (n / 3 + 1) : ℕ) : ℚ) := by exact_mod_cast h2
      push_cast at hh
      linarith
    constructor
    · push_cast
      exact h1q
    · push_cast
      exact h2q
  have hR : A047245 (n + 1) =
      3 * ⌊(n : ℚ) / 3⌋ + ((n : ℤ) + 1) := by
    first
      | rfl
      | simp [A047245, P17271376881862961864.a, SequenceMachineLib.memo_apply]
  rw [hnat n, hR, hfloor]
  push_cast
  ring
