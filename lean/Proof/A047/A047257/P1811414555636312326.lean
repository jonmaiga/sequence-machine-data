import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `record[2*or(2, n)]-n` -/
theorem A047257.P1811414555636312326.correct : A047257.P1811414555636312326.Spec := by
  have hb0 : ∀ x : ℕ, x.testBit 0 = decide (x % 2 = 1) := by
    intro x
    have hmod : x.testBit 0 = (x % 2).testBit 0 := by
      have h := Nat.testBit_mod_two_pow x 1 0
      simpa using h.symm
    rw [hmod]
    have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
    rcases hx with hx | hx <;> simp [hx]
  have hb1 : ∀ x : ℕ, x.testBit 1 = true ↔ (x / 2) % 2 = 1 := by
    intro x
    have e : x.testBit 1 = (x / 2).testBit 0 := by
      simpa using Nat.testBit_succ x 0
    rw [e, hb0]
    simp
  have hb_ge : ∀ (x i : ℕ), x.testBit (i + 2) = (x / 4).testBit i := by
    intro x i
    calc
      x.testBit (i + 2) = (x / 2).testBit (i + 1) := by
        simpa using Nat.testBit_succ x (i + 1)
      _ = ((x / 2) / 2).testBit i := Nat.testBit_succ (x / 2) i
      _ = (x / 4).testBit i := by simp [Nat.div_div_eq_div_mul]
  have htwo : ∀ i : ℕ, i ≠ 1 → (2 : ℕ).testBit i = false := by
    intro i hi
    by_cases hi0 : i = 0
    · subst hi0
      decide
    · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 2 := ⟨i - 2, by omega⟩
      have hh := Nat.testBit_two_pow_of_ne (n := 1) (m := i' + 2) (by omega)
      simpa using hh
  have hlor_lt : ∀ j : ℕ, j % 4 < 2 → Nat.lor 2 j = j + 2 := by
    intro j hj
    apply Nat.eq_of_testBit_eq
    intro i
    show ((2 : ℕ) ||| j).testBit i = (j + 2).testBit i
    rw [Nat.testBit_lor]
    by_cases hi1 : i = 1
    · subst hi1
      have h2 : (2 : ℕ).testBit 1 = true := by decide
      have hR : (j + 2).testBit 1 = true := (hb1 (j + 2)).mpr (by omega)
      simp [h2, hR]
    · have h2 := htwo i hi1
      simp only [h2, Bool.false_or]
      by_cases hi0 : i = 0
      · subst hi0
        rw [hb0 j, hb0 (j + 2), show (j + 2) % 2 = j % 2 by omega]
      · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 2 := ⟨i - 2, by omega⟩
        rw [hb_ge j i', hb_ge (j + 2) i', show j / 4 = (j + 2) / 4 by omega]
  have hlor_ge : ∀ j : ℕ, 2 ≤ j % 4 → Nat.lor 2 j = j := by
    intro j hj
    apply Nat.eq_of_testBit_eq
    intro i
    show ((2 : ℕ) ||| j).testBit i = j.testBit i
    rw [Nat.testBit_lor]
    by_cases hi1 : i = 1
    · subst hi1
      have h2 : (2 : ℕ).testBit 1 = true := by decide
      have hR : j.testBit 1 = true := (hb1 j).mpr (by omega)
      simp [h2, hR]
    · have h2 := htwo i hi1
      simp only [h2, Bool.false_or]
  have hf_lt : ∀ j : ℕ, j % 4 < 2 → P1811414555636312326.f1 j = 2 * j + 4 := by
    intro j hj
    show 2 * Nat.lor 2 j = 2 * j + 4
    rw [hlor_lt j hj]
    ring
  have hf_ge : ∀ j : ℕ, 2 ≤ j % 4 → P1811414555636312326.f1 j = 2 * j := by
    intro j hj
    show 2 * Nat.lor 2 j = 2 * j
    rw [hlor_ge j hj]
  have hf_bound : ∀ j : ℕ, P1811414555636312326.f1 j ≤ 2 * j + 4 := by
    intro j
    by_cases hj : j % 4 < 2
    · have h := hf_lt j hj
      omega
    · have hj2 : 2 ≤ j % 4 := by omega
      have h := hf_ge j hj2
      omega
  have hrec_iff : ∀ j : ℕ, (∀ l < j, P1811414555636312326.f1 l < P1811414555636312326.f1 j) ↔ j % 4 < 2 := by
    intro j
    constructor
    · intro hj
      by_contra hcon
      push_neg at hcon
      have hjge : 2 ≤ j := by omega
      have h1 := hj (j - 2) (by omega)
      have hmod : (j - 2) % 4 < 2 := by omega
      rw [hf_lt (j - 2) hmod, hf_ge j hcon] at h1
      omega
    · intro hj l hl
      have hbound := hf_bound l
      rw [hf_lt j hj]
      omega
  have hcount0 : ∀ k : ℕ, Nat.count (fun j => ∀ l < j, P1811414555636312326.f1 l < P1811414555636312326.f1 j) (4 * k) = 2 * k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hP0 : ∀ l < 4 * k, P1811414555636312326.f1 l < P1811414555636312326.f1 (4 * k) :=
        (hrec_iff (4 * k)).mpr (by omega)
      have hP1 : ∀ l < 4 * k + 1, P1811414555636312326.f1 l < P1811414555636312326.f1 (4 * k + 1) :=
        (hrec_iff (4 * k + 1)).mpr (by omega)
      have hP2 : ¬ ∀ l < 4 * k + 2, P1811414555636312326.f1 l < P1811414555636312326.f1 (4 * k + 2) := by
        intro hh
        have hcc := (hrec_iff (4 * k + 2)).mp hh
        omega
      have hP3 : ¬ ∀ l < 4 * k + 3, P1811414555636312326.f1 l < P1811414555636312326.f1 (4 * k + 3) := by
        intro hh
        have hcc := (hrec_iff (4 * k + 3)).mp hh
        omega
      rw [show 4 * (k + 1) = 4 * k + 4 by ring,
        show 4 * k + 4 = (4 * k + 3) + 1 by ring, Nat.count_succ, if_neg hP3,
        show 4 * k + 3 = (4 * k + 2) + 1 by ring, Nat.count_succ, if_neg hP2,
        show 4 * k + 2 = (4 * k + 1) + 1 by ring, Nat.count_succ, if_pos hP1,
        show 4 * k + 1 = (4 * k) + 1 by ring, Nat.count_succ, if_pos hP0, ih]
      omega
  have hcount1 : ∀ k : ℕ, Nat.count (fun j => ∀ l < j, P1811414555636312326.f1 l < P1811414555636312326.f1 j) (4 * k + 1) = 2 * k + 1 := by
    intro k
    have hP0 : ∀ l < 4 * k, P1811414555636312326.f1 l < P1811414555636312326.f1 (4 * k) :=
      (hrec_iff (4 * k)).mpr (by omega)
    rw [show 4 * k + 1 = (4 * k) + 1 by ring, Nat.count_succ, if_pos hP0, hcount0 k]
  have hnth_even : ∀ k : ℕ, Nat.nth (fun j => ∀ l < j, P1811414555636312326.f1 l < P1811414555636312326.f1 j) (2 * k) = 4 * k := by
    intro k
    have hP0 : ∀ l < 4 * k, P1811414555636312326.f1 l < P1811414555636312326.f1 (4 * k) :=
      (hrec_iff (4 * k)).mpr (by omega)
    have h : Nat.nth (fun j => ∀ l < j, P1811414555636312326.f1 l < P1811414555636312326.f1 j)
        (Nat.count (fun j => ∀ l < j, P1811414555636312326.f1 l < P1811414555636312326.f1 j) (4 * k)) = 4 * k :=
      Nat.nth_count hP0
    rw [hcount0 k] at h
    exact h
  have hnth_odd : ∀ k : ℕ, Nat.nth (fun j => ∀ l < j, P1811414555636312326.f1 l < P1811414555636312326.f1 j) (2 * k + 1) = 4 * k + 1 := by
    intro k
    have hP1 : ∀ l < 4 * k + 1, P1811414555636312326.f1 l < P1811414555636312326.f1 (4 * k + 1) :=
      (hrec_iff (4 * k + 1)).mpr (by omega)
    have h : Nat.nth (fun j => ∀ l < j, P1811414555636312326.f1 l < P1811414555636312326.f1 j)
        (Nat.count (fun j => ∀ l < j, P1811414555636312326.f1 l < P1811414555636312326.f1 j) (4 * k + 1)) = 4 * k + 1 :=
      Nat.nth_count hP1
    rw [hcount1 k] at h
    exact h
  have haeq : ∀ m : ℕ, P1811414555636312326.a m =
      (P1811414555636312326.f1 (Nat.nth (fun j => ∀ l < j, P1811414555636312326.f1 l < P1811414555636312326.f1 j) m) : ℤ) - (m : ℤ) := by
    intro m
    simp only [P1811414555636312326.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
  have hAeq : ∀ m : ℕ, A047257 (m + 1) = 3 * ((m + 1 : ℕ) : ℤ) - (-1) ^ (m + 1) := by
    intro m
    simp [A047257, P17360872395196729872.a]
  intro n
  obtain ⟨k, rfl | rfl⟩ : ∃ k, n = 2 * k ∨ n = 2 * k + 1 := ⟨n / 2, by omega⟩
  · rw [haeq (2 * k), hAeq (2 * k), hnth_even k, hf_lt (4 * k) (by omega)]
    have hpow : (-1 : ℤ) ^ (2 * k + 1) = -1 := by
      rw [pow_succ, pow_mul]
      simp
    rw [hpow]
    push_cast
    ring
  · rw [haeq (2 * k + 1), hAeq (2 * k + 1), hnth_odd k, hf_lt (4 * k + 1) (by omega)]
    have hpow : (-1 : ℤ) ^ (2 * k + 1 + 1) = 1 := by
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, pow_mul]
      simp
    rw [hpow]
    push_cast
    ring
