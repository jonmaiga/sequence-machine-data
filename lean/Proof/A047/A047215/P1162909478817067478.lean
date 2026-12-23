import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[gcd(2, n)+1]-3` -/
theorem A047215.P1162909478817067478.correct : A047215.P1162909478817067478.Spec := by
  intro n
  have hgcd_even : ∀ k : ℕ, Nat.gcd 2 (2 * k) = 2 := by
    intro k
    apply Nat.dvd_antisymm
    · exact Nat.gcd_dvd_left 2 (2 * k)
    · apply Nat.dvd_gcd_iff.mpr
      exact ⟨dvd_refl 2, ⟨k, by ring⟩⟩
  have hgcd_odd : ∀ k : ℕ, Nat.gcd 2 (2 * k + 1) = 1 := by
    intro k
    have h1 : Nat.gcd 2 (2 * k + 1) ∣ 2 := Nat.gcd_dvd_left 2 (2 * k + 1)
    have h2 : Nat.gcd 2 (2 * k + 1) ∣ 2 * k :=
      dvd_trans h1 ⟨k, by ring⟩
    have hz1 : (Nat.gcd 2 (2 * k + 1) : ℤ) ∣ ((2 * k + 1 : ℕ) : ℤ) := by
      exact_mod_cast Nat.gcd_dvd_right 2 (2 * k + 1)
    have hz2 : (Nat.gcd 2 (2 * k + 1) : ℤ) ∣ ((2 * k : ℕ) : ℤ) := by
      exact_mod_cast h2
    have hdiff := dvd_sub hz1 hz2
    have e : ((2 * k + 1 : ℕ) : ℤ) - ((2 * k : ℕ) : ℤ) = 1 := by
      push_cast
      ring
    rw [e] at hdiff
    have hdvd1 : Nat.gcd 2 (2 * k + 1) ∣ 1 := by
      exact_mod_cast hdiff
    exact Nat.dvd_one.mp hdvd1
  have hf_even : ∀ k : ℕ, P1162909478817067478.f1 (2 * k) = 3 := by
    intro k
    simp only [P1162909478817067478.f1, SequenceMachineLib.memo_apply]
    rw [hgcd_even k]
  have hf_odd : ∀ k : ℕ, P1162909478817067478.f1 (2 * k + 1) = 2 := by
    intro k
    simp only [P1162909478817067478.f1, SequenceMachineLib.memo_apply]
    rw [hgcd_odd k]
  have hfloor_even : ∀ k : ℕ, A047215 (2 * k) = ((5 * k : ℕ) : ℤ) := by
    intro k
    simp only [A047215, A047215.P13086733239284223739.a,
      SequenceMachineLib.memo_apply]
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  have hfloor_odd : ∀ k : ℕ, A047215 (2 * k + 1) = ((5 * k + 2 : ℕ) : ℤ) := by
    intro k
    simp only [A047215, A047215.P13086733239284223739.a,
      SequenceMachineLib.memo_apply]
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  have hstep : ∀ m : ℕ, P1162909478817067478.a (m + 1) =
      P1162909478817067478.a m + (P1162909478817067478.f1 (m + 1) : ℤ) := by
    intro m
    simp only [P1162909478817067478.a, SequenceMachineLib.memo_apply,
      Finset.sum_range_succ]
    push_cast
    ring
  have step1 : ∀ k : ℕ, P1162909478817067478.a (2 * (k + 1)) =
      P1162909478817067478.a (2 * k + 1) + 3 := by
    intro k
    have h := hstep (2 * k + 1)
    have e : 2 * k + 1 + 1 = 2 * (k + 1) := by ring
    rw [e, hf_even (k + 1)] at h
    push_cast at h
    exact h
  have step2 : ∀ k : ℕ, P1162909478817067478.a (2 * (k + 1) + 1) =
      P1162909478817067478.a (2 * (k + 1)) + 2 := by
    intro k
    have h := hstep (2 * (k + 1))
    rw [hf_odd (k + 1)] at h
    push_cast at h
    exact h
  have key : ∀ k : ℕ, P1162909478817067478.a (2 * k) = A047215 (2 * k) ∧
      P1162909478817067478.a (2 * k + 1) = A047215 (2 * k + 1) := by
    intro k
    induction k with
    | zero =>
      constructor <;> norm_num [P1162909478817067478.a, P1162909478817067478.f1,
        A047215, A047215.P13086733239284223739.a,
        SequenceMachineLib.memo_apply]
    | succ k ih =>
      obtain ⟨ih0, ih1⟩ := ih
      have hfirst : P1162909478817067478.a (2 * (k + 1)) =
          A047215 (2 * (k + 1)) := by
        rw [step1 k, ih1, hfloor_odd k, hfloor_even (k + 1)]
        push_cast
        ring
      constructor
      · exact hfirst
      · rw [step2 k, hfirst, hfloor_even (k + 1), hfloor_odd (k + 1)]
        push_cast
        ring
  obtain ⟨k, hk | hk⟩ : ∃ k : ℕ, n = 2 * k ∨ n = 2 * k + 1 := ⟨n / 2, by omega⟩
  · rw [hk]
    exact (key k).1
  · rw [hk]
    exact (key k).2
