import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[abs(a(n-3))]` with `a(0)=1, a(1)=2, a(2)=2, a(3)=3` -/
theorem A047391.P10525567000540770263.correct : A047391.P10525567000540770263.Spec := by
  have hf0 : P10525567000540770263.f1 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [1, 2, 2, 3]
      (fun n f1 => f1 (n - 3)) (n := 0) (by norm_num)
    simpa [P10525567000540770263.f1] using h
  have hf1 : P10525567000540770263.f1 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [1, 2, 2, 3]
      (fun n f1 => f1 (n - 3)) (n := 1) (by norm_num)
    simpa [P10525567000540770263.f1] using h
  have hf2 : P10525567000540770263.f1 2 = 2 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [1, 2, 2, 3]
      (fun n f1 => f1 (n - 3)) (n := 2) (by norm_num)
    simpa [P10525567000540770263.f1] using h
  have hf3 : P10525567000540770263.f1 3 = 3 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [1, 2, 2, 3]
      (fun n f1 => f1 (n - 3)) (n := 3) (by norm_num)
    simpa [P10525567000540770263.f1] using h
  have hfrec : ∀ m, 4 ≤ m → P10525567000540770263.f1 m =
      P10525567000540770263.f1 (m - 3) := by
    intro m hm
    have h := SequenceMachineLib.rec_of_le (α := ℕ) [1, 2, 2, 3]
      (fun n f1 => f1 (n - 3)) (n := m) (by simpa using hm)
    simpa [P10525567000540770263.f1, show m - 3 < m by omega] using h
  have hblock : ∀ k, P10525567000540770263.f1 (3 * k + 1) = 2 ∧
      P10525567000540770263.f1 (3 * k + 2) = 2 ∧
      P10525567000540770263.f1 (3 * k + 3) = 3 := by
    intro k
    induction k with
    | zero => exact ⟨hf1, hf2, hf3⟩
    | succ k ih =>
        obtain ⟨h1, h2, h3⟩ := ih
        refine ⟨?_, ?_, ?_⟩
        · rw [show 3 * (k + 1) + 1 = 3 * k + 4 by ring,
            hfrec (3 * k + 4) (by omega), show 3 * k + 4 - 3 = 3 * k + 1 by omega, h1]
        · rw [show 3 * (k + 1) + 2 = 3 * k + 5 by ring,
            hfrec (3 * k + 5) (by omega), show 3 * k + 5 - 3 = 3 * k + 2 by omega, h2]
        · rw [show 3 * (k + 1) + 3 = 3 * k + 6 by ring,
            hfrec (3 * k + 6) (by omega), show 3 * k + 6 - 3 = 3 * k + 3 by omega, h3]
  have ha_def : ∀ n, P10525567000540770263.a n =
      ∑ j ∈ Finset.range (n + 1), P10525567000540770263.f1 j := fun n => rfl
  have ha_succ : ∀ n, (P10525567000540770263.a (n + 1) : ℤ) =
      (P10525567000540770263.a n : ℤ) + (P10525567000540770263.f1 (n + 1) : ℤ) := by
    intro n
    have hnat : P10525567000540770263.a (n + 1) =
        P10525567000540770263.a n + P10525567000540770263.f1 (n + 1) := by
      rw [ha_def (n + 1), ha_def n, Finset.sum_range_succ]
    rw [hnat]
    push_cast
    ring
  have hfloor : ∀ m : ℕ, ⌊((4 * (m + 1) : ℤ) - 1 : ℚ) / 3⌋ =
      (((4 * m + 3) / 3 : ℕ) : ℤ) := by
    intro m
    have heq : (((4 * (m + 1) : ℤ) - 1 : ℚ) / 3) =
        ((4 * m + 3 : ℕ) : ℚ) / 3 := by
      push_cast
      ring
    rw [heq, Int.floor_eq_iff]
    have hleN : ((4 * m + 3) / 3 : ℕ) * 3 ≤ 4 * m + 3 := by omega
    have hltN : 4 * m + 3 < (((4 * m + 3) / 3 : ℕ) + 1) * 3 := by omega
    constructor
    · rw [le_div_iff₀ (show (0 : ℚ) < 3 by norm_num)]
      exact_mod_cast hleN
    · rw [div_lt_iff₀ (show (0 : ℚ) < 3 by norm_num)]
      exact_mod_cast hltN
  have hmain : ∀ n, (P10525567000540770263.a n : ℤ) =
      (n : ℤ) + (((4 * n + 3) / 3 : ℕ) : ℤ) := by
    intro n
    induction n with
    | zero =>
        rw [ha_def 0]
        simp [hf0]
    | succ n ih =>
        rw [ha_succ n, ih]
        have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
        rcases hmod with hm | hm | hm
        · obtain ⟨k, hk⟩ : ∃ k, n = 3 * k := ⟨n / 3, by omega⟩
          subst hk
          rw [(hblock k).1]
          have d1 : (4 * (3 * k) + 3) / 3 = 4 * k + 1 := by omega
          have d2 : (4 * (3 * k + 1) + 3) / 3 = 4 * k + 2 := by omega
          rw [d1, d2]
          push_cast
          ring
        · obtain ⟨k, hk⟩ : ∃ k, n = 3 * k + 1 := ⟨n / 3, by omega⟩
          subst hk
          rw [show 3 * k + 1 + 1 = 3 * k + 2 by ring, (hblock k).2.1]
          have d1 : (4 * (3 * k + 1) + 3) / 3 = 4 * k + 2 := by omega
          have d2 : (4 * (3 * k + 2) + 3) / 3 = 4 * k + 3 := by omega
          rw [d1, d2]
          push_cast
          ring
        · obtain ⟨k, hk⟩ : ∃ k, n = 3 * k + 2 := ⟨n / 3, by omega⟩
          subst hk
          rw [show 3 * k + 2 + 1 = 3 * k + 3 by ring, (hblock k).2.2]
          have d1 : (4 * (3 * k + 2) + 3) / 3 = 4 * k + 3 := by omega
          have d2 : (4 * (3 * k + 3) + 3) / 3 = 4 * k + 5 := by omega
          rw [d1, d2]
          push_cast
          ring
  intro n
  have hrhs : A047391 (n + 1) =
      (n : ℤ) + ⌊((4 * (n + 1) : ℤ) - 1 : ℚ) / 3⌋ := rfl
  rw [hrhs, hfloor n]
  exact hmain n
