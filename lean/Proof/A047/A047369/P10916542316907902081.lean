import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `lt[n, n*(n+1)%7]` -/
theorem A047369.P10916542316907902081.correct : A047369.P10916542316907902081.Spec := by
  intro n
  have hpS : ∀ k : ℕ, k + 1 + 2 * (k / 5) < (k + 1 + 2 * (k / 5)) * ((k + 1 + 2 * (k / 5) + 1) % 7) := by
    intro k
    have hk : 1 < (k + 1 + 2 * (k / 5) + 1) % 7 := by omega
    have hlt : (k + 1 + 2 * (k / 5)) * 1 < (k + 1 + 2 * (k / 5)) * ((k + 1 + 2 * (k / 5) + 1) % 7) := by
      gcongr <;> omega
    simpa using hlt
  have hcount : ∀ k : ℕ, Nat.count (fun j : ℕ => j < j * ((j + 1) % 7)) (k + 1 + 2 * (k / 5)) = k := by
    intro k
    induction k with
    | zero => simp [Nat.count_succ]
    | succ k ih =>
      by_cases h4 : k % 5 = 4
      · have hm' : k + 1 + 1 + 2 * ((k + 1) / 5) = (k + 1 + 2 * (k / 5) + 1 + 1 + 1) := by omega
        have hnot1 : ¬ ((k + 1 + 2 * (k / 5) + 1) < (k + 1 + 2 * (k / 5) + 1) * ((k + 1 + 2 * (k / 5) + 1 + 1) % 7)) := by
          have hmod : (k + 1 + 2 * (k / 5) + 1 + 1) % 7 = 0 := by omega
          rw [hmod]
          simp
        have hnot2 : ¬ ((k + 1 + 2 * (k / 5) + 1 + 1) < (k + 1 + 2 * (k / 5) + 1 + 1) * ((k + 1 + 2 * (k / 5) + 1 + 1 + 1) % 7)) := by
          have hmod : (k + 1 + 2 * (k / 5) + 1 + 1 + 1) % 7 = 1 := by omega
          rw [hmod]
          simp
        simp [hm', Nat.count_succ, (hpS k), hnot1, hnot2, ih]
      · have hm' : k + 1 + 1 + 2 * ((k + 1) / 5) = (k + 1 + 2 * (k / 5)) + 1 := by omega
        simp [hm', Nat.count_succ, (hpS k), ih]
  have hn_eq : Nat.nth (fun j : ℕ => j < j * ((j + 1) % 7)) n = n + 1 + 2 * (n / 5) := by
    have h := Nat.nth_count (p := fun j : ℕ => j < j * ((j + 1) % 7)) (n := n + 1 + 2 * (n / 5)) (hpS n)
    rw [hcount n] at h
    exact h
  have hnat : 5 * (n / 5) + n % 5 = n := by omega
  have hq : (n : ℚ) = 5 * ((n / 5 : ℕ) : ℚ) + ((n % 5 : ℕ) : ℚ) := by
    have hcast0 : ((5 * (n / 5) + n % 5 : ℕ) : ℚ) = (n : ℚ) := by exact_mod_cast hnat
    push_cast at hcast0
    linarith
  have hmodlt : ((n % 5 : ℕ) : ℚ) < 5 := by
    have ht : n % 5 < 5 := Nat.mod_lt n (by norm_num)
    exact_mod_cast ht
  have hmodge : (0 : ℚ) ≤ ((n % 5 : ℕ) : ℚ) := by positivity
  have hlow : ((n / 5 : ℕ) : ℚ) ≤ (n : ℚ) / 5 := by linarith
  have hhigh : (n : ℚ) / 5 < ((n / 5 : ℕ) : ℚ) + 1 := by linarith
  have hf : ⌊(n : ℚ) / 5⌋ = ((n / 5 : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff]
    constructor
    · push_cast
      exact hlow
    · push_cast
      exact hhigh
  have hcast : ((n + 1 + 2 * (n / 5) : ℕ) : ℤ) = (n + 1 : ℤ) + 2 * ⌊(n : ℚ) / 5⌋ := by
    rw [hf]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
  have hnthcast : ((Nat.nth (fun j : ℕ => j < j * ((j + 1) % 7)) n : ℕ) : ℤ) = ((n + 1 + 2 * (n / 5) : ℕ) : ℤ) := by
    rw [hn_eq]
  exact hnthcast.trans hcast
