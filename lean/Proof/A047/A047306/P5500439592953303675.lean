import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[Δ[A001106(n)]]` -/
theorem A047306.P5500439592953303675.correct : A047306.P5500439592953303675.Spec := by
  classical
  have hAsucc : ∀ n : ℕ, A001106 (n + 1) = A001106 n + (7 * ((n : ℤ) + 1) - 6) := by
    intro n
    have hlen : ([0] : List ℤ).length ≤ n + 1 := by simp
    simp only [A001106, A001106.P14394773760670510598.a]
    rw [SequenceMachineLib.rec_of_le _ _ hlen]
    simp <;> ring
  have hf2 : ∀ n : ℕ, P5500439592953303675.f2 n = A001106 n := by
    intro n
    simp [P5500439592953303675.f2]
  have hf1 : ∀ j : ℕ, P5500439592953303675.f1 j = 7 * (j : ℤ) + 1 := by
    intro j
    simp only [P5500439592953303675.f1, SequenceMachineLib.memo_apply, hf2]
    rw [hAsucc j]
    ring
  have hiff : ∀ x : ℕ, (∀ j, P5500439592953303675.f1 j ≠ (x : ℤ)) ↔ x % 7 ≠ 1 := by
    intro x
    constructor
    · intro hx hx1
      apply hx (x / 7)
      rw [hf1]
      have hnat : x = 7 * (x / 7) + 1 := by omega
      omega
    · intro hx j hj
      rw [hf1] at hj
      apply hx
      omega
  have hcount : ∀ m : ℕ, Nat.count (fun x : ℕ => ∀ j, P5500439592953303675.f1 j ≠ (x : ℤ)) m = m - (m + 5) / 7 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      by_cases hm : m % 7 = 1
      · have hp : ¬ (∀ j, P5500439592953303675.f1 j ≠ (m : ℤ)) := fun h => (hiff m).mp h hm
        rw [if_neg hp]
        omega
      · have hp : ∀ j, P5500439592953303675.f1 j ≠ (m : ℤ) := (hiff m).mpr hm
        rw [if_pos hp]
        omega
  have hfA : ∀ n : ℕ, P5500439592953303675.a n = n + (n + 5) / 6 := by
    intro n
    have hp_g : ∀ j, P5500439592953303675.f1 j ≠ ((n + (n + 5) / 6 : ℕ) : ℤ) := by
      apply (hiff _).mpr
      omega
    have hcount_g : Nat.count (fun x : ℕ => ∀ j, P5500439592953303675.f1 j ≠ (x : ℤ)) (n + (n + 5) / 6) = n := by
      rw [hcount]
      omega
    have hnth : Nat.nth (fun x : ℕ => ∀ j, P5500439592953303675.f1 j ≠ (x : ℤ)) n = n + (n + 5) / 6 := by
      have h := Nat.nth_count (p := fun x : ℕ => ∀ j, P5500439592953303675.f1 j ≠ (x : ℤ)) hp_g
      rw [hcount_g] at h
      exact h
    simp only [P5500439592953303675.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    exact hnth
  intro n
  rw [hfA n]
  have hfloor : ⌊(((n : ℤ) - 1 : ℚ) / 6)⌋ = (((n + 5) / 6 : ℕ) : ℤ) - 1 := by
    rw [Int.floor_eq_iff]
    constructor
    · have h1 : 6 * ((n + 5) / 6) ≤ n + 5 := by omega
      have h1q : (6 : ℚ) * (((n + 5) / 6 : ℕ) : ℚ) ≤ (n : ℚ) + 5 := by
        exact_mod_cast h1
      simp only [Int.cast_sub, Int.cast_natCast, Int.cast_one]
      linarith
    · have h2 : n + 5 < 6 * (((n + 5) / 6) + 1) := by omega
      have h2q : (n : ℚ) + 5 < 6 * ((((n + 5) / 6 : ℕ) : ℚ) + 1) := by
        exact_mod_cast h2
      simp only [Int.cast_sub, Int.cast_natCast, Int.cast_one]
      linarith
  have hn : n + 1 - 1 = n := by omega
  simp only [A047306, P11163622498851156011.a, SequenceMachineLib.memo_apply, hn]
  rw [hfloor]
  push_cast
  ring
