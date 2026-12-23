import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `1/3*(7*(n+1)-5-A049347(n+1))` -/
theorem A047391.P330545514570423810.correct : A047391.P330545514570423810.Spec := by
  intro n
  obtain ⟨k, hk⟩ : ∃ k, n = 3 * k ∨ n = 3 * k + 1 ∨ n = 3 * k + 2 := ⟨n / 3, by omega⟩
  have hfloor0 : ∀ m k : ℕ, m = 3 * k → ⌊((4 * (m + 1) : ℤ) - 1 : ℚ) / 3⌋ = 4 * (k : ℤ) + 1 := by
    intro m k hm
    subst hm
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  have hfloor1 : ∀ m k : ℕ, m = 3 * k + 1 → ⌊((4 * (m + 1) : ℤ) - 1 : ℚ) / 3⌋ = 4 * (k : ℤ) + 2 := by
    intro m k hm
    subst hm
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  have hfloor2 : ∀ m k : ℕ, m = 3 * k + 2 → ⌊((4 * (m + 1) : ℤ) - 1 : ℚ) / 3⌋ = 4 * (k : ℤ) + 3 := by
    intro m k hm
    subst hm
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  have hmod0 : ∀ m k : ℕ, m = 3 * k → A049347 (m + 1) = -1 := by
    intro m k hm
    subst hm
    simp only [A049347, A049347.P9996747395155426839.a, SequenceMachineLib.memo_apply]
    have h : (3 * k + 1 + 2) % 3 = 0 := by omega
    rw [h]
    norm_num
  have hmod1 : ∀ m k : ℕ, m = 3 * k + 1 → A049347 (m + 1) = 0 := by
    intro m k hm
    subst hm
    simp only [A049347, A049347.P9996747395155426839.a, SequenceMachineLib.memo_apply]
    have h : (3 * k + 1 + 1 + 2) % 3 = 1 := by omega
    rw [h]
    norm_num
  have hmod2 : ∀ m k : ℕ, m = 3 * k + 2 → A049347 (m + 1) = 1 := by
    intro m k hm
    subst hm
    simp only [A049347, A049347.P9996747395155426839.a, SequenceMachineLib.memo_apply]
    have h : (3 * k + 2 + 1 + 2) % 3 = 2 := by omega
    rw [h]
    norm_num
  have hsub : n + 1 - 1 = n := by omega
  simp only [P330545514570423810.a, A047391, A047391.P4342711291905320168.a, SequenceMachineLib.memo_apply, hsub]
  rcases hk with hk | hk | hk
  · subst hk
    rw [hfloor0 (3 * k) k rfl, hmod0 (3 * k) k rfl]
    push_cast
    ring
  · subst hk
    rw [hfloor1 (3 * k + 1) k rfl, hmod1 (3 * k + 1) k rfl]
    push_cast
    ring
  · subst hk
    rw [hfloor2 (3 * k + 2) k rfl, hmod2 (3 * k + 2) k rfl]
    push_cast
    ring
