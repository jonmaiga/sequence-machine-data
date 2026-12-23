import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `record[xor(5, n)-1]-n` -/
theorem A047257.P6833569786569763869.correct : A047257.P6833569786569763869.Spec := by
  have hf1 : ∀ j, P6833569786569763869.f1 j = (Nat.xor 5 j : ℤ) - 1 := by
    intro j
    simp only [P6833569786569763869.f1, SequenceMachineLib.memo_apply]
  have hmod : ∀ x : ℕ, Nat.xor 5 x % 8 = Nat.xor 5 (x % 8) := by
    intro x
    have h : (5 ^^^ x) % 2 ^ 3 = (5 % 2 ^ 3) ^^^ (x % 2 ^ 3) := Nat.xor_mod_two_pow
    show (5 ^^^ x) % 8 = 5 ^^^ (x % 8)
    simpa using h
  have hdiv : ∀ x : ℕ, Nat.xor 5 x / 8 = x / 8 := by
    intro x
    have h : (5 ^^^ x) / 2 ^ 3 = (5 / 2 ^ 3) ^^^ (x / 2 ^ 3) := Nat.xor_div_two_pow
    show (5 ^^^ x) / 8 = x / 8
    simpa using h
  have hxor_formula : ∀ j : ℕ, Nat.xor 5 j = 8 * (j / 8) + Nat.xor 5 (j % 8) := by
    intro j
    have hm := hmod j
    have hd := hdiv j
    omega
  have hxor_block : ∀ q r : ℕ, r < 8 → Nat.xor 5 (8 * q + r) = 8 * q + Nat.xor 5 r := by
    intro q r hr
    rw [hxor_formula]
    have h1 : (8 * q + r) / 8 = q := by omega
    have h2 : (8 * q + r) % 8 = r := by omega
    rw [h1, h2]
  have hc_le7 : ∀ r : ℕ, r < 8 → Nat.xor 5 r ≤ 7 := by
    intro r hr
    interval_cases r <;> decide
  have hc_le5 : ∀ r : ℕ, r < 8 → r ≠ 0 → r ≠ 2 → r ≠ 3 → Nat.xor 5 r ≤ 5 := by
    intro r hr h0 h2 h3
    interval_cases r <;> first
      | contradiction
      | decide
  have hc_lt2 : ∀ r : ℕ, r < 2 → Nat.xor 5 r ≤ 5 := by
    intro r hr
    interval_cases r <;> decide
  have hxor_8k : ∀ k : ℕ, Nat.xor 5 (8 * k) = 8 * k + 5 := by
    intro k
    have h := hxor_block k 0 (by norm_num)
    have hc0 : Nat.xor 5 0 = 5 := by decide
    rw [hc0] at h
    simpa using h
  have hxor_8k2 : ∀ k : ℕ, Nat.xor 5 (8 * k + 2) = 8 * k + 7 := by
    intro k
    have h := hxor_block k 2 (by norm_num)
    have hc2 : Nat.xor 5 2 = 7 := by decide
    rw [hc2] at h
    exact h
  have hrec_iff : ∀ j, (∀ l < j, P6833569786569763869.f1 l < P6833569786569763869.f1 j) ↔ (j % 8 = 0 ∨ j % 8 = 2) := by
    intro j
    constructor
    · intro hrec
      by_contra hnot
      have h0 : j % 8 ≠ 0 := fun h => hnot (Or.inl h)
      have h2 : j % 8 ≠ 2 := fun h => hnot (Or.inr h)
      have hrlt : j % 8 < 8 := Nat.mod_lt j (by norm_num)
      by_cases h3 : j % 8 = 3
      · have hl_lt : 8 * (j / 8) + 2 < j := by omega
        have hlt := hrec (8 * (j / 8) + 2) hl_lt
        have hc3 : Nat.xor 5 3 = 6 := by decide
        have hxorj : Nat.xor 5 j = 8 * (j / 8) + 6 := by
          rw [hxor_formula j, h3, hc3]
        simp only [hf1] at hlt
        rw [hxor_8k2 (j / 8), hxorj] at hlt
        push_cast at hlt
        omega
      · have hl_lt : 8 * (j / 8) < j := by omega
        have hlt := hrec (8 * (j / 8)) hl_lt
        have hcle : Nat.xor 5 (j % 8) ≤ 5 := hc_le5 (j % 8) hrlt h0 h2 h3
        simp only [hf1] at hlt
        rw [hxor_8k (j / 8), hxor_formula j] at hlt
        push_cast at hlt
        omega
    · intro hj l hl
      have hnat : Nat.xor 5 l < Nat.xor 5 j := by
        have hxl := hxor_formula l
        have hxj := hxor_formula j
        have hcl : Nat.xor 5 (l % 8) ≤ 7 := hc_le7 (l % 8) (Nat.mod_lt l (by norm_num))
        rcases hj with hj0 | hj2
        · have hc0 : Nat.xor 5 0 = 5 := by decide
          rw [hj0, hc0] at hxj
          have hq : l / 8 < j / 8 := by omega
          omega
        · have hc2 : Nat.xor 5 2 = 7 := by decide
          rw [hj2, hc2] at hxj
          by_cases hq : l / 8 < j / 8
          · omega
          · have hql : l / 8 = j / 8 := by omega
            have hrlt : l % 8 < 2 := by omega
            have hcl5 : Nat.xor 5 (l % 8) ≤ 5 := hc_lt2 (l % 8) hrlt
            omega
      rw [hf1 l, hf1 j]
      omega
  have hcount_formula : ∀ m, Nat.count (fun j => j % 8 = 0 ∨ j % 8 = 2) m = 2 * (m / 8) + (if 0 < m % 8 then 1 else 0) + (if 2 < m % 8 then 1 else 0) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      split_ifs with hif <;> omega
  have hcount_even : ∀ k, Nat.count (fun j => j % 8 = 0 ∨ j % 8 = 2) (8 * k) = 2 * k := by
    intro k
    rw [hcount_formula]
    split_ifs <;> omega
  have hcount_oddpt : ∀ k, Nat.count (fun j => j % 8 = 0 ∨ j % 8 = 2) (8 * k + 2) = 2 * k + 1 := by
    intro k
    rw [hcount_formula]
    split_ifs <;> omega
  have hnth_even : ∀ k, Nat.nth (fun j => j % 8 = 0 ∨ j % 8 = 2) (2 * k) = 8 * k := by
    intro k
    have hpb : (fun j => j % 8 = 0 ∨ j % 8 = 2) (8 * k) := by
      dsimp only
      left
      omega
    have hcb := hcount_even k
    have h1 : Nat.nth (fun j => j % 8 = 0 ∨ j % 8 = 2) (Nat.count (fun j => j % 8 = 0 ∨ j % 8 = 2) (8 * k)) = 8 * k := by
      first
        | apply Nat.nth_count <;> assumption
        | apply Nat.nth_count_of_infinite <;> assumption
        | apply Nat.nth_count_of_forall_exists <;> assumption
    rw [hcb] at h1
    exact h1
  have hnth_odd : ∀ k, Nat.nth (fun j => j % 8 = 0 ∨ j % 8 = 2) (2 * k + 1) = 8 * k + 2 := by
    intro k
    have hpb : (fun j => j % 8 = 0 ∨ j % 8 = 2) (8 * k + 2) := by
      dsimp only
      right
      omega
    have hcb := hcount_oddpt k
    have h1 : Nat.nth (fun j => j % 8 = 0 ∨ j % 8 = 2) (Nat.count (fun j => j % 8 = 0 ∨ j % 8 = 2) (8 * k + 2)) = 8 * k + 2 := by
      first
        | apply Nat.nth_count <;> assumption
        | apply Nat.nth_count_of_infinite <;> assumption
        | apply Nat.nth_count_of_forall_exists <;> assumption
    rw [hcb] at h1
    exact h1
  have hA : ∀ m : ℕ, A047257 (m + 1) = 3 * ((m : ℤ) + 1) - (-1 : ℤ) ^ (m + 1) := by
    intro m
    simp only [A047257, A047257.P17360872395196729872.a, SequenceMachineLib.memo_apply]
    have hm : m + 1 - 1 = m := by omega
    rw [hm]
  have hparity : ∀ n : ℕ, (∃ k, n = 2 * k) ∨ (∃ k, n = 2 * k + 1) := by
    intro n
    by_cases h : n % 2 = 0
    · left
      exact ⟨n / 2, by omega⟩
    · right
      exact ⟨n / 2, by omega⟩
  have hfun : (fun j => ∀ l < j, P6833569786569763869.f1 l < P6833569786569763869.f1 j) = (fun j => j % 8 = 0 ∨ j % 8 = 2) := by
    funext j
    exact propext (hrec_iff j)
  intro n
  rcases hparity n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hpow1 : (-1 : ℤ) ^ (2 * k + 1) = -1 := by
      rw [pow_succ, pow_mul]
      simp
    simp only [P6833569786569763869.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq, hfun, hnth_even]
    rw [hf1, hxor_8k k, hA (2 * k), hpow1]
    push_cast
    ring
  · have hpow2 : (-1 : ℤ) ^ ((2 * k + 1) + 1) = 1 := by
      have he : (2 * k + 1) + 1 = 2 * (k + 1) := by ring
      rw [he, pow_mul]
      simp
    simp only [P6833569786569763869.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq, hfun, hnth_odd]
    rw [hf1, hxor_8k2 k, hA (2 * k + 1), hpow2]
    push_cast
    ring
