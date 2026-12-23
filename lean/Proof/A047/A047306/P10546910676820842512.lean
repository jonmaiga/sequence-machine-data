import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[A008589(n)+1]` -/
theorem A047306.P10546910676820842512.correct : A047306.P10546910676820842512.Spec := by
  intro n
  classical
  have hf : ∀ j : ℕ, A047306.P10546910676820842512.f1 j = 7 * (j : ℤ) + 1 := by
    intro j
    simp only [A047306.P10546910676820842512.f1, A008589,
      A008589.P8963889148823201939.a, SequenceMachineLib.memo_apply]
    push_cast
    ring
  have hp_iff : ∀ x : ℕ,
      (∀ j : ℕ, A047306.P10546910676820842512.f1 j ≠ (x : ℤ)) ↔ x % 7 ≠ 1 := by
    intro x
    constructor
    · intro h hx
      apply h (x / 7)
      rw [hf]
      omega
    · intro h j hj
      rw [hf] at hj
      apply h
      omega
  have ha : A047306.P10546910676820842512.a n =
      Nat.nth (fun x : ℕ => ∀ j : ℕ,
        A047306.P10546910676820842512.f1 j ≠ (x : ℤ)) n := by
    simp only [A047306.P10546910676820842512.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
  have hcount_formula : ∀ y : ℕ,
      Nat.count (fun x : ℕ => ∀ j : ℕ,
        A047306.P10546910676820842512.f1 j ≠ (x : ℤ)) y = y - (y + 5) / 7 := by
    intro y
    induction y with
    | zero => simp
    | succ y ih =>
        have hy := hp_iff y
        rw [Nat.count_succ, ih]
        by_cases hmod : y % 7 = 1
        · have hnot : ¬ (∀ j : ℕ,
              A047306.P10546910676820842512.f1 j ≠ ((y : ℕ) : ℤ)) := by
            intro hh
            exact (hy.mp hh) hmod
          rw [if_neg hnot]
          omega
        · have hyes : ∀ j : ℕ,
              A047306.P10546910676820842512.f1 j ≠ ((y : ℕ) : ℤ) := hy.mpr hmod
          rw [if_pos hyes]
          omega
  by_cases hn : n = 0
  · subst hn
    have hp0 : ∀ j : ℕ, A047306.P10546910676820842512.f1 j ≠ ((0 : ℕ) : ℤ) :=
      (hp_iff 0).mpr (by decide)
    have hnth0 : Nat.nth (fun x : ℕ => ∀ j : ℕ,
        A047306.P10546910676820842512.f1 j ≠ (x : ℤ)) 0 = 0 := by
      have h := Nat.nth_count (p := fun x : ℕ => ∀ j : ℕ,
        A047306.P10546910676820842512.f1 j ≠ (x : ℤ)) hp0
      simpa using h
    have hsub0 : 0 + 1 - 1 = 0 := by omega
    have hfloor0 : ⌊((((0 : ℕ) : ℤ) - 1 : ℚ) / 6)⌋ = -1 := by
      rw [Int.floor_eq_iff]
      constructor <;> norm_num
    rw [ha, hnth0]
    simp only [A047306, hsub0,
      A047306.P11163622498851156011.a, SequenceMachineLib.memo_apply]
    rw [hfloor0]
    norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    set q := m / 6 with hqdef
    set s := m % 6 with hsdef
    have hm_eq : m = 6 * q + s := by omega
    have hs : s < 6 := by omega
    have hpv : ∀ j : ℕ, A047306.P10546910676820842512.f1 j ≠
        ((7 * q + s + 2 : ℕ) : ℤ) := (hp_iff _).mpr (by omega)
    have hcount : Nat.count (fun x : ℕ => ∀ j : ℕ,
        A047306.P10546910676820842512.f1 j ≠ (x : ℤ)) (7 * q + s + 2) = m + 1 := by
      rw [hcount_formula]
      omega
    have hnth : Nat.nth (fun x : ℕ => ∀ j : ℕ,
        A047306.P10546910676820842512.f1 j ≠ (x : ℤ)) (m + 1) = 7 * q + s + 2 := by
      have h := Nat.nth_count (p := fun x : ℕ => ∀ j : ℕ,
        A047306.P10546910676820842512.f1 j ≠ (x : ℤ)) hpv
      rw [hcount] at h
      exact h
    have hfloor : ⌊((((m + 1 : ℕ) : ℤ) - 1 : ℚ) / 6)⌋ = (q : ℤ) := by
      rw [Int.floor_eq_iff]
      have hmq : (m : ℚ) = 6 * (q : ℚ) + (s : ℚ) := by exact_mod_cast hm_eq
      have hs0 : (0 : ℚ) ≤ (s : ℚ) := by positivity
      have hs6 : (s : ℚ) < 6 := by exact_mod_cast hs
      constructor <;> push_cast <;> rw [hmq] <;> linarith
    have hsub : m + 1 + 1 - 1 = m + 1 := by omega
    rw [ha, hnth]
    simp only [A047306, hsub,
      A047306.P11163622498851156011.a, SequenceMachineLib.memo_apply]
    rw [hfloor]
    push_cast
    omega
