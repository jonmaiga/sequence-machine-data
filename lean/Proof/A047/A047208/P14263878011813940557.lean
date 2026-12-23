import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `lt[0, val((2-n)²+1, 5)]` -/
theorem A047208.P14263878011813940557.correct : A047208.P14263878011813940557.Spec := by
  have hv : ∀ j : ℕ, SequenceMachineLib.valuation ((2 - (j : ℤ)) ^ 2 + 1).toNat 5 = 0 ↔ ¬ 5 ∣ ((2 - (j : ℤ)) ^ 2 + 1).toNat := by
    intro j
    have hpos : 0 < ((2 - (j : ℤ)) ^ 2 + 1).toNat := by
      have hsq := sq_nonneg (2 - (j : ℤ))
      have h1 : (0 : ℤ) < (2 - (j : ℤ)) ^ 2 + 1 := by omega
      omega
    unfold SequenceMachineLib.valuation
    split_ifs with h
    · constructor
      · intro hh
        simp at hh
      · intro hh
        exact absurd h.2.2 hh
    · constructor
      · intro _
        intro hdvd
        exact h ⟨by norm_num, hpos, hdvd⟩
      · intro _
        rfl
  have hk : ∀ k : ℕ, (5 ∣ k ^ 2 + 1 ↔ k % 5 = 2 ∨ k % 5 = 3) := by
    intro k
    have hkdecomp : k = 5 * (k / 5) + k % 5 := by omega
    have hexp : k ^ 2 + 1 = 5 * (5 * (k / 5) ^ 2 + 2 * (k / 5) * (k % 5)) + ((k % 5) ^ 2 + 1) := by
      nth_rewrite 1 [hkdecomp]
      ring
    have hmod : (k ^ 2 + 1) % 5 = ((k % 5) ^ 2 + 1) % 5 := by
      rw [hexp]
      omega
    have hdvd : (5 ∣ k ^ 2 + 1 ↔ 5 ∣ (k % 5) ^ 2 + 1) := by
      simp only [Nat.dvd_iff_mod_eq_zero, hmod]
    rw [hdvd]
    have hcases : k % 5 = 0 ∨ k % 5 = 1 ∨ k % 5 = 2 ∨ k % 5 = 3 ∨ k % 5 = 4 := by omega
    rcases hcases with h | h | h | h | h <;> rw [h] <;> decide
  have hdvdM : ∀ j : ℕ, (5 ∣ ((2 - (j : ℤ)) ^ 2 + 1).toNat ↔ j % 5 = 0 ∨ j % 5 = 4) := by
    intro j
    by_cases hj : j ≤ 2
    · have hM : ((2 - (j : ℤ)) ^ 2 + 1).toNat = (2 - j) ^ 2 + 1 := by
        have h1 : (2 - (j : ℤ)) = (((2 - j : ℕ)) : ℤ) := by omega
        have hcast : (2 - (j : ℤ)) ^ 2 + 1 = (((2 - j) ^ 2 + 1 : ℕ) : ℤ) := by simp [h1]
        rw [hcast, Int.toNat_natCast]
      rw [hM, hk (2 - j)]
      constructor <;> intro h <;> omega
    · have hj2 : 2 ≤ j := by omega
      have hM : ((2 - (j : ℤ)) ^ 2 + 1).toNat = (j - 2) ^ 2 + 1 := by
        have h1 : (2 - (j : ℤ)) = -(((j - 2 : ℕ)) : ℤ) := by omega
        have hcast : (2 - (j : ℤ)) ^ 2 + 1 = (((j - 2) ^ 2 + 1 : ℕ) : ℤ) := by simp [h1]
        rw [hcast, Int.toNat_natCast]
      rw [hM, hk (j - 2)]
      constructor <;> intro h <;> omega
  have hp_iff : ∀ j : ℕ, P14263878011813940557.f1 j < P14263878011813940557.f2 j ↔ j % 5 = 0 ∨ j % 5 = 4 := by
    intro j
    simp only [P14263878011813940557.f1, P14263878011813940557.f2, SequenceMachineLib.memo_apply]
    constructor
    · intro h
      have hne : SequenceMachineLib.valuation ((2 - (j : ℤ)) ^ 2 + 1).toNat 5 ≠ 0 := by omega
      have hdvd : 5 ∣ ((2 - (j : ℤ)) ^ 2 + 1).toNat := by
        by_contra hd
        exact hne ((hv j).mpr hd)
      exact (hdvdM j).mp hdvd
    · intro h
      have hdvd : 5 ∣ ((2 - (j : ℤ)) ^ 2 + 1).toNat := (hdvdM j).mpr h
      have hne : SequenceMachineLib.valuation ((2 - (j : ℤ)) ^ 2 + 1).toNat 5 ≠ 0 := by
        intro hz
        exact ((hv j).mp hz) hdvd
      omega
  have hp_b : ∀ n : ℕ, (fun j => P14263878011813940557.f1 j < P14263878011813940557.f2 j) (5 * (n / 2) + 4 * (n % 2)) := by
    intro n
    show P14263878011813940557.f1 (5 * (n / 2) + 4 * (n % 2)) < P14263878011813940557.f2 (5 * (n / 2) + 4 * (n % 2))
    rw [hp_iff]
    have hpar : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases hpar with h | h
    · left
      omega
    · right
      omega
  have hcount : ∀ n : ℕ, Nat.count (fun j => P14263878011813940557.f1 j < P14263878011813940557.f2 j) (5 * (n / 2) + 4 * (n % 2)) = n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      by_cases hpar : n % 2 = 0
      · have hb : 5 * ((n + 1) / 2) + 4 * ((n + 1) % 2) = (5 * (n / 2) + 4 * (n % 2)) + 4 := by omega
        have h1 : ¬ (fun j => P14263878011813940557.f1 j < P14263878011813940557.f2 j) ((5 * (n / 2) + 4 * (n % 2)) + 1) := by
          show ¬ P14263878011813940557.f1 ((5 * (n / 2) + 4 * (n % 2)) + 1) < P14263878011813940557.f2 ((5 * (n / 2) + 4 * (n % 2)) + 1)
          rw [hp_iff]
          omega
        have h2 : ¬ (fun j => P14263878011813940557.f1 j < P14263878011813940557.f2 j) ((5 * (n / 2) + 4 * (n % 2)) + 2) := by
          show ¬ P14263878011813940557.f1 ((5 * (n / 2) + 4 * (n % 2)) + 2) < P14263878011813940557.f2 ((5 * (n / 2) + 4 * (n % 2)) + 2)
          rw [hp_iff]
          omega
        have h3 : ¬ (fun j => P14263878011813940557.f1 j < P14263878011813940557.f2 j) ((5 * (n / 2) + 4 * (n % 2)) + 3) := by
          show ¬ P14263878011813940557.f1 ((5 * (n / 2) + 4 * (n % 2)) + 3) < P14263878011813940557.f2 ((5 * (n / 2) + 4 * (n % 2)) + 3)
          rw [hp_iff]
          omega
        rw [hb,
          show (5 * (n / 2) + 4 * (n % 2)) + 4 = ((5 * (n / 2) + 4 * (n % 2)) + 3) + 1 by omega,
          show (5 * (n / 2) + 4 * (n % 2)) + 3 = ((5 * (n / 2) + 4 * (n % 2)) + 2) + 1 by omega,
          show (5 * (n / 2) + 4 * (n % 2)) + 2 = ((5 * (n / 2) + 4 * (n % 2)) + 1) + 1 by omega,
          Nat.count_succ, Nat.count_succ, Nat.count_succ, Nat.count_succ, ih]
        simp [h1, h2, h3, hp_b n]
      · have hb : 5 * ((n + 1) / 2) + 4 * ((n + 1) % 2) = (5 * (n / 2) + 4 * (n % 2)) + 1 := by omega
        rw [hb, Nat.count_succ, ih]
        simp [hp_b n]
  have hnth : ∀ n : ℕ, SequenceMachineLib.nth (fun j => P14263878011813940557.f1 j < P14263878011813940557.f2 j) n = 5 * (n / 2) + 4 * (n % 2) := by
    intro n
    have hnc : Nat.nth (fun j => P14263878011813940557.f1 j < P14263878011813940557.f2 j) (Nat.count (fun j => P14263878011813940557.f1 j < P14263878011813940557.f2 j) (5 * (n / 2) + 4 * (n % 2))) = 5 * (n / 2) + 4 * (n % 2) := Nat.nth_count (hp_b n)
    rw [hcount n] at hnc
    rw [SequenceMachineLib.nth_eq]
    exact hnc
  have hB : ∀ n : ℕ, A047208.P14497428806713299572.a n = 5 * (n / 2) + 4 * (n % 2) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 2
      · interval_cases n <;> simp [A047208.P14497428806713299572.a, SequenceMachineLib.rec_of_lt]
      · have hn2 : 2 ≤ n := by omega
        have hrec : A047208.P14497428806713299572.a n = A047208.P14497428806713299572.a (n - 2) + 5 := by
          simp only [A047208.P14497428806713299572.a]
          rw [SequenceMachineLib.rec_of_le (α := ℕ) [0, 4] (fun n a => a (n - 2) + 5) (n := n) hn2]
          simp [show n - 2 < n by omega]
        rw [hrec, ih (n - 2) (by omega)]
        omega
  intro n
  have ha : P14263878011813940557.a n = SequenceMachineLib.nth (fun j => P14263878011813940557.f1 j < P14263878011813940557.f2 j) n := by
    simp [P14263878011813940557.a]
  rw [ha, hnth n]
  have hRhs : A047208 (n + 1) = ((A047208.P14497428806713299572.a n : ℕ) : ℤ) := by
    simp [A047208]
  rw [hRhs, hB n]
