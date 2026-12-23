import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[A016993(n)]` -/
theorem A047306.P1111372069808225237.correct : A047306.P1111372069808225237.Spec := by
  intro n
  classical
  have hf : ∀ j, A047306.P1111372069808225237.f1 j = (((7 * j + 1 : ℕ)) : ℤ) := by
    intro j
    simp only [A047306.P1111372069808225237.f1, A016993, A016993.P16783903167149097063.a, SequenceMachineLib.memo_apply]
  have hp_iff : ∀ x : ℕ, (∀ j, A047306.P1111372069808225237.f1 j ≠ (x : ℤ)) ↔ x % 7 ≠ 1 := by
    intro x
    constructor
    · intro h hx
      apply h (x / 7)
      rw [hf]
      have hxeq : 7 * (x / 7) + 1 = x := by omega
      rw [hxeq]
    · intro hmod j hj
      rw [hf] at hj
      have hj' : 7 * j + 1 = x := by exact_mod_cast hj
      exact hmod (by omega)
  have hfloor_eq : ∀ k : ℕ, ⌊((k : ℤ) - 1 : ℚ) / 6⌋ = (((k + 5) / 6 : ℕ) : ℤ) - 1 := by
    intro k
    set q := (k + 5) / 6 with hq
    have h1 : q * 6 ≤ k + 5 := by omega
    have h2 : k + 5 < (q + 1) * 6 := by omega
    have h1q : (q : ℚ) * 6 ≤ (k : ℚ) + 5 := by exact_mod_cast h1
    have h2q : (k : ℚ) + 5 < ((q : ℚ) + 1) * 6 := by exact_mod_cast h2
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  have hkey : ∀ k : ℕ, Nat.count (fun x => ∀ j, A047306.P1111372069808225237.f1 j ≠ (x : ℤ)) (k + (k + 5) / 6) = k ∧ (k + (k + 5) / 6) % 7 ≠ 1 := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, by omega⟩
      simp
    | succ k ih =>
      obtain ⟨ihc, ihm⟩ := ih
      have hmod' : (k + 1 + (k + 1 + 5) / 6) % 7 ≠ 1 := by omega
      have hstep : (k + 1 + (k + 1 + 5) / 6) = (k + (k + 5) / 6) + 1 ∨ (k + 1 + (k + 1 + 5) / 6) = (k + (k + 5) / 6) + 2 := by omega
      refine ⟨?_, hmod'⟩
      have hpe : ∀ j, A047306.P1111372069808225237.f1 j ≠ (((k + (k + 5) / 6 : ℕ)) : ℤ) := (hp_iff _).mpr ihm
      cases hstep with
      | inl hstep =>
        rw [hstep, Nat.count_succ, if_pos hpe, ihc]
      | inr hstep =>
        have hmidmod : ((k + (k + 5) / 6) + 1) % 7 = 1 := by omega
        have hnotp : ¬ ∀ j, A047306.P1111372069808225237.f1 j ≠ (((k + (k + 5) / 6) + 1 : ℕ) : ℤ) := fun hp => (hp_iff _).mp hp hmidmod
        have he2 : (k + (k + 5) / 6) + 2 = ((k + (k + 5) / 6) + 1) + 1 := by omega
        rw [hstep, he2, Nat.count_succ, Nat.count_succ, if_pos hpe, if_neg hnotp, ihc]
  have he_p : ∀ j, A047306.P1111372069808225237.f1 j ≠ ((n + (n + 5) / 6 : ℕ) : ℤ) := (hp_iff _).mpr (hkey n).2
  have hnth : Nat.nth (fun x => ∀ j, A047306.P1111372069808225237.f1 j ≠ (x : ℤ)) n = n + (n + 5) / 6 := by
    have h := Nat.nth_count (p := fun x => ∀ j, A047306.P1111372069808225237.f1 j ≠ (x : ℤ)) he_p
    rw [(hkey n).1] at h
    exact h
  have ha : A047306.P1111372069808225237.a n = n + (n + 5) / 6 := by
    simp only [A047306.P1111372069808225237.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    exact hnth
  rw [ha]
  simp only [A047306, A047306.P11163622498851156011.a, SequenceMachineLib.memo_apply]
  rw [hfloor_eq]
  push_cast
  omega
