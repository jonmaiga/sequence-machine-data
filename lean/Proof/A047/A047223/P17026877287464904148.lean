import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[abs(a(n-3))]` with `a(0)=1, a(1)=1, a(2)=1, a(3)=3` -/
theorem A047223.P17026877287464904148.correct : A047223.P17026877287464904148.Spec := by
  have hf0 : P17026877287464904148.f1 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [1, 1, 1, 3]
      (fun n f1 => f1 (n - 3)) (n := 0) (by decide)
    simpa [P17026877287464904148.f1] using h
  have hf1 : P17026877287464904148.f1 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [1, 1, 1, 3]
      (fun n f1 => f1 (n - 3)) (n := 1) (by decide)
    simpa [P17026877287464904148.f1] using h
  have hf2 : P17026877287464904148.f1 2 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [1, 1, 1, 3]
      (fun n f1 => f1 (n - 3)) (n := 2) (by decide)
    simpa [P17026877287464904148.f1] using h
  have hf3 : P17026877287464904148.f1 3 = 3 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [1, 1, 1, 3]
      (fun n f1 => f1 (n - 3)) (n := 3) (by decide)
    simpa [P17026877287464904148.f1] using h
  have hfrec : ∀ m, 4 ≤ m → P17026877287464904148.f1 m =
      P17026877287464904148.f1 (m - 3) := by
    intro m hm
    have h := SequenceMachineLib.rec_of_le (α := ℕ) [1, 1, 1, 3]
      (fun n f1 => f1 (n - 3)) (n := m) (by simpa using hm)
    have hlt : m - 3 < m := by omega
    simpa [P17026877287464904148.f1, hlt] using h
  have hform : ∀ k, P17026877287464904148.f1 (3 * k + 1) = 1 ∧
      P17026877287464904148.f1 (3 * k + 2) = 1 ∧
      P17026877287464904148.f1 (3 * k + 3) = 3 := by
    intro k
    induction k with
    | zero => exact ⟨hf1, hf2, hf3⟩
    | succ k ih =>
      obtain ⟨ih1, ih2, ih3⟩ := ih
      refine ⟨?_, ?_, ?_⟩
      · have hr := hfrec (3 * k + 4) (by omega)
        rw [show 3 * k + 4 - 3 = 3 * k + 1 by omega, ih1] at hr
        rw [show 3 * (k + 1) + 1 = 3 * k + 4 by ring]
        exact hr
      · have hr := hfrec (3 * k + 5) (by omega)
        rw [show 3 * k + 5 - 3 = 3 * k + 2 by omega, ih2] at hr
        rw [show 3 * (k + 1) + 2 = 3 * k + 5 by ring]
        exact hr
      · have hr := hfrec (3 * k + 6) (by omega)
        rw [show 3 * k + 6 - 3 = 3 * k + 3 by omega, ih3] at hr
        rw [show 3 * (k + 1) + 3 = 3 * k + 6 by ring]
        exact hr
  have hsum : ∀ k, (∑ j ∈ Finset.range (3 * k + 1),
        P17026877287464904148.f1 j) = 5 * k + 1 ∧
      (∑ j ∈ Finset.range (3 * k + 2),
        P17026877287464904148.f1 j) = 5 * k + 2 ∧
      (∑ j ∈ Finset.range (3 * k + 3),
        P17026877287464904148.f1 j) = 5 * k + 3 := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, ?_, ?_⟩ <;>
        simp [Finset.sum_range_succ, hf0, hf1, hf2]
    | succ k ih =>
      obtain ⟨ih1, ih2, ih3⟩ := ih
      have hformk := hform k
      have hformk1 := hform (k + 1)
      have step1 : (∑ j ∈ Finset.range (3 * (k + 1) + 1),
          P17026877287464904148.f1 j) = 5 * (k + 1) + 1 := by
        rw [show 3 * (k + 1) + 1 = (3 * k + 3) + 1 by ring,
          Finset.sum_range_succ, ih3, hformk.2.2]
        ring
      have step2 : (∑ j ∈ Finset.range (3 * (k + 1) + 2),
          P17026877287464904148.f1 j) = 5 * (k + 1) + 2 := by
        rw [show 3 * (k + 1) + 2 = (3 * (k + 1) + 1) + 1 by ring,
          Finset.sum_range_succ, step1, hformk1.1]
      have step3 : (∑ j ∈ Finset.range (3 * (k + 1) + 3),
          P17026877287464904148.f1 j) = 5 * (k + 1) + 3 := by
        rw [show 3 * (k + 1) + 3 = (3 * (k + 1) + 2) + 1 by ring,
          Finset.sum_range_succ, step2, hformk1.2.1]
      exact ⟨step1, step2, step3⟩
  intro n
  have hnat : (∑ j ∈ Finset.range (n + 1),
      P17026877287464904148.f1 j) = n + 1 + 2 * (n / 3) := by
    have hr : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases hr with h | h | h
    · rw [show n + 1 = 3 * (n / 3) + 1 by omega, (hsum (n / 3)).1]
      omega
    · rw [show n + 1 = 3 * (n / 3) + 2 by omega, (hsum (n / 3)).2.1]
      omega
    · rw [show n + 1 = 3 * (n / 3) + 3 by omega, (hsum (n / 3)).2.2]
      omega
  have hfloor : ⌊(n : ℚ) / 3⌋ = ((n / 3 : ℕ) : ℤ) := by
    set k := n / 3 with hk
    have h1 : 3 * k ≤ n := by rw [hk]; omega
    have h2 : n < 3 * (k + 1) := by rw [hk]; omega
    have h1q : (3 : ℚ) * (k : ℚ) ≤ (n : ℚ) := by exact_mod_cast h1
    have h2q : (n : ℚ) < 3 * ((k : ℚ) + 1) := by exact_mod_cast h2
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  have hR : A047223 (n + 1) =
      2 * ⌊(n : ℚ) / 3⌋ + (n + 1 : ℤ) := rfl
  have ha : P17026877287464904148.a n =
      ∑ j ∈ Finset.range (n + 1), P17026877287464904148.f1 j := rfl
  rw [ha, hnat, hR, hfloor]
  push_cast
  ring
