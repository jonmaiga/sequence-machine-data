import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[abs(a(n-3))]` with `a(0)=0, a(1)=3, a(2)=3, a(3)=1` -/
theorem A047281.P13313991490647219338.correct : A047281.P13313991490647219338.Spec := by
  have hf0 : P13313991490647219338.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 3, 3, 1] (fun n f1 => f1 (n - 3)) (n := 0) (by decide)
    simpa [P13313991490647219338.f1] using h
  have hf1 : P13313991490647219338.f1 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 3, 3, 1] (fun n f1 => f1 (n - 3)) (n := 1) (by decide)
    simpa [P13313991490647219338.f1] using h
  have hf2 : P13313991490647219338.f1 2 = 3 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 3, 3, 1] (fun n f1 => f1 (n - 3)) (n := 2) (by decide)
    simpa [P13313991490647219338.f1] using h
  have hf3 : P13313991490647219338.f1 3 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 3, 3, 1] (fun n f1 => f1 (n - 3)) (n := 3) (by decide)
    simpa [P13313991490647219338.f1] using h
  have hfstep3 : ∀ n, 1 ≤ n → P13313991490647219338.f1 (n + 3) = P13313991490647219338.f1 n := by
    intro n hn
    have hlen : ([0, 3, 3, 1] : List ℕ).length ≤ n + 3 := by
      show 4 ≤ n + 3
      omega
    have h := SequenceMachineLib.rec_of_le (α := ℕ) [0, 3, 3, 1] (fun n f1 => f1 (n - 3)) (n := n + 3) hlen
    simpa [P13313991490647219338.f1, show n < n + 3 by omega, show n + 3 - 3 = n by omega] using h
  have hf_triple : ∀ k, P13313991490647219338.f1 (3 * k + 1) = 3 ∧ P13313991490647219338.f1 (3 * k + 2) = 3 ∧ P13313991490647219338.f1 (3 * k + 3) = 1 := by
    intro k
    induction k with
    | zero =>
      exact ⟨by simpa using hf1, by simpa using hf2, by simpa using hf3⟩
    | succ k ih =>
      obtain ⟨ih1, ih2, ih3⟩ := ih
      refine ⟨?_, ?_, ?_⟩
      · rw [show 3 * (k + 1) + 1 = (3 * k + 1) + 3 by ring, hfstep3 (3 * k + 1) (by omega), ih1]
      · rw [show 3 * (k + 1) + 2 = (3 * k + 2) + 3 by ring, hfstep3 (3 * k + 2) (by omega), ih2]
      · rw [show 3 * (k + 1) + 3 = (3 * k + 3) + 3 by ring, hfstep3 (3 * k + 3) (by omega), ih3]
  have ha_succ : ∀ n, P13313991490647219338.a (n + 1) = P13313991490647219338.a n + P13313991490647219338.f1 (n + 1) := by
    intro n
    simp only [P13313991490647219338.a, SequenceMachineLib.memo_apply, Finset.sum_range_succ]
  have ha_succZ : ∀ n, (P13313991490647219338.a (n + 1) : ℤ) = (P13313991490647219338.a n : ℤ) + (P13313991490647219338.f1 (n + 1) : ℤ) := by
    intro n
    exact_mod_cast ha_succ n
  have ha0 : P13313991490647219338.a 0 = 0 := by
    simp [P13313991490647219338.a, hf0]
  have ha1 : P13313991490647219338.a 1 = 3 := by
    have h := ha_succ 0
    simpa [ha0, hf1] using h
  have ha2 : P13313991490647219338.a 2 = 6 := by
    have h := ha_succ 1
    simpa [ha1, hf2] using h
  have ha3 : P13313991490647219338.a 3 = 7 := by
    have h := ha_succ 2
    simpa [ha2, hf3] using h
  have hS : ∀ k, (P13313991490647219338.a (3 * k) : ℤ) = 7 * (k : ℤ) ∧ (P13313991490647219338.a (3 * k + 1) : ℤ) = 7 * (k : ℤ) + 3 ∧ (P13313991490647219338.a (3 * k + 2) : ℤ) = 7 * (k : ℤ) + 6 ∧ (P13313991490647219338.a (3 * k + 3) : ℤ) = 7 * (k : ℤ) + 7 := by
    intro k
    induction k with
    | zero =>
      exact ⟨by simp [ha0], by simp [ha1], by simp [ha2], by simp [ha3]⟩
    | succ k ih =>
      obtain ⟨ih0, ih1, ih2, ih3⟩ := ih
      obtain ⟨gf1, gf2, gf3⟩ := hf_triple (k + 1)
      have e0 : (P13313991490647219338.a (3 * (k + 1)) : ℤ) = 7 * ((k + 1 : ℕ) : ℤ) := by
        rw [show 3 * (k + 1) = 3 * k + 3 by ring, ih3]
        push_cast
        ring
      have e1 : (P13313991490647219338.a (3 * (k + 1) + 1) : ℤ) = 7 * ((k + 1 : ℕ) : ℤ) + 3 := by
        rw [ha_succZ (3 * (k + 1)), e0, gf1]
        push_cast
        ring
      have gf2' : P13313991490647219338.f1 ((3 * (k + 1) + 1) + 1) = 3 := by
        rw [show (3 * (k + 1) + 1) + 1 = 3 * (k + 1) + 2 by ring]
        exact gf2
      have e2 : (P13313991490647219338.a (3 * (k + 1) + 2) : ℤ) = 7 * ((k + 1 : ℕ) : ℤ) + 6 := by
        rw [show 3 * (k + 1) + 2 = (3 * (k + 1) + 1) + 1 by ring, ha_succZ (3 * (k + 1) + 1), e1, gf2']
        push_cast
        ring
      have gf3' : P13313991490647219338.f1 ((3 * (k + 1) + 2) + 1) = 1 := by
        rw [show (3 * (k + 1) + 2) + 1 = 3 * (k + 1) + 3 by ring]
        exact gf3
      have e3 : (P13313991490647219338.a (3 * (k + 1) + 3) : ℤ) = 7 * ((k + 1 : ℕ) : ℤ) + 7 := by
        rw [show 3 * (k + 1) + 3 = (3 * (k + 1) + 2) + 1 by ring, ha_succZ (3 * (k + 1) + 2), e2, gf3']
        push_cast
        ring
      exact ⟨e0, e1, e2, e3⟩
  have hfloor_eq : ∀ k r : ℕ, r < 3 → ⌊(((3 * k + r : ℕ) : ℚ) / 3)⌋ = (k : ℤ) := by
    intro k r hr
    rw [Int.floor_eq_iff]
    have hrQ : (r : ℚ) < 3 := by exact_mod_cast hr
    have hr0 : (0 : ℚ) ≤ (r : ℚ) := by exact_mod_cast Nat.zero_le r
    refine ⟨?_, ?_⟩ <;> push_cast <;> linarith
  have hRHS : ∀ m : ℕ, A047281 (m + 1) = 3 * (m : ℤ) - 2 * ⌊((m : ℚ) / 3)⌋ := by
    intro m
    simp [A047281, A047281.P516580499956932432.a]
  intro n
  obtain ⟨k, r, hrlt, hn⟩ : ∃ k r : ℕ, r < 3 ∧ n = 3 * k + r := ⟨n / 3, n % 3, Nat.mod_lt n (by norm_num), by omega⟩
  subst hn
  rw [hRHS]
  have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases hr_cases with hr | hr | hr
  · subst hr
    have hflo : ⌊(((3 * k : ℕ) : ℚ) / 3)⌋ = (k : ℤ) := by
      simpa using hfloor_eq k 0 (by norm_num)
    simp only [add_zero]
    rw [hflo, (hS k).1]
    push_cast
    ring
  · subst hr
    rw [hfloor_eq k 1 (by norm_num), (hS k).2.1]
    push_cast
    ring
  · subst hr
    rw [hfloor_eq k 2 (by norm_num), (hS k).2.2.1]
    push_cast
    ring
