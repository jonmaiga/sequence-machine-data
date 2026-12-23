import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `2*n-∑[char[or(3, n)]]` -/
theorem A047379.P15641589002721255893.correct : A047379.P15641589002721255893.Spec := by
  show ∀ n, P15641589002721255893.a n = A047379 (n + 1)
  intro n
  classical
  have hf2 : ∀ k, P15641589002721255893.f2 k = Nat.lor 3 k := by
    intro k
    rfl
  have h3_0 : Nat.testBit 3 0 = true := by decide
  have h3_1 : Nat.testBit 3 1 = true := by decide
  have hbit3 : ∀ i, 2 ≤ i → Nat.testBit 3 i = false := by
    intro i hi
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
    simp [Nat.testBit_succ]
  have hlor_mod : ∀ k, (Nat.lor 3 k) % 4 = 3 := by
    intro k
    have ht0 : Nat.testBit (Nat.lor 3 k) 0 = true := by
      show (3 ||| k).testBit 0 = true
      rw [Nat.testBit_lor]
      simp [h3_0]
    have ht1 : Nat.testBit (Nat.lor 3 k) 1 = true := by
      show (3 ||| k).testBit 1 = true
      rw [Nat.testBit_lor]
      simp [h3_1]
    have h0 : (Nat.lor 3 k) % 2 = 1 := by
      simpa using ht0
    have h1 : ((Nat.lor 3 k) / 2) % 2 = 1 := by
      rw [Nat.testBit_succ] at ht1
      simpa using ht1
    omega
  have hlor_eq : ∀ k, k % 4 = 3 → Nat.lor 3 k = k := by
    intro k hk
    have hk0 : Nat.testBit k 0 = true := by
      have h2 : k % 2 = 1 := by omega
      simpa using h2
    have hk1 : Nat.testBit k 1 = true := by
      have h2 : (k / 2) % 2 = 1 := by omega
      rw [Nat.testBit_succ]
      simpa using h2
    apply Nat.eq_of_testBit_eq
    intro i
    show (3 ||| k).testBit i = k.testBit i
    rw [Nat.testBit_lor]
    by_cases hi0 : i = 0
    · subst hi0
      simp [h3_0, hk0]
    · by_cases hi1 : i = 1
      · subst hi1
        simp [h3_1, hk1]
      · have hi2 : 2 ≤ i := by omega
        simp [hbit3 i hi2]
  have hex : ∀ j, (∃ k, P15641589002721255893.f2 k = j) ↔ j % 4 = 3 := by
    intro j
    constructor
    · rintro ⟨k, hk⟩
      rw [hf2 k] at hk
      have hkm := hlor_mod k
      omega
    · intro hj
      exact ⟨j, by rw [hf2 j]; exact hlor_eq j hj⟩
  have hf1 : ∀ j, P15641589002721255893.f1 j = if j % 4 = 3 then 1 else 0 := by
    intro j
    have hfi : P15641589002721255893.f1 j = if ∃ k, P15641589002721255893.f2 k = j then 1 else 0 := rfl
    rw [hfi]
    by_cases hj : j % 4 = 3
    · rw [if_pos ((hex j).mpr hj), if_pos hj]
    · rw [if_neg (fun h => hj ((hex j).mp h)), if_neg hj]
  have hsum : ∀ m, (∑ j ∈ Finset.range m, P15641589002721255893.f1 j) = m / 4 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, hf1 m]
      by_cases hm : m % 4 = 3 <;> simp [hm] <;> omega
  have hL : P15641589002721255893.a n = (2 * n : ℤ) - ((∑ j ∈ Finset.range (n + 1), P15641589002721255893.f1 j : ℕ) : ℤ) := rfl
  have hR : A047379 (n + 1) = ⌊((7 * (n + 1) : ℤ) - 5 : ℚ) / 4⌋ := rfl
  rw [hL, hR, hsum (n + 1)]
  obtain ⟨q, r, hr, hn⟩ : ∃ q r, r < 4 ∧ n + 1 = 4 * q + r := ⟨(n + 1) / 4, (n + 1) % 4, Nat.mod_lt _ (by norm_num), by omega⟩
  have hq : (n + 1) / 4 = q := by omega
  rw [hq]
  have hnQ : (n : ℚ) + 1 = 4 * (q : ℚ) + (r : ℚ) := by exact_mod_cast hn
  interval_cases r <;> push_cast at hnQ <;> symm <;> rw [Int.floor_eq_iff] <;> constructor <;> push_cast <;> linarith [hnQ]
