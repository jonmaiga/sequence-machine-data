import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[∑[(n%4)²%7]]-2` -/
theorem A047351.P4493281106993097138.correct : A047351.P4493281106993097138.Spec := by
  classical
  have hf2 : ∀ j : ℕ, P4493281106993097138.f2 j = (j % 4) ^ 2 % 7 := by
    intro j
    simp only [P4493281106993097138.f2, SequenceMachineLib.memo_apply]
  have hf1_step : ∀ n : ℕ, P4493281106993097138.f1 (n + 1) = P4493281106993097138.f1 n + P4493281106993097138.f2 (n + 1) := by
    intro n
    simp only [P4493281106993097138.f1, SequenceMachineLib.memo_apply]
    rw [Finset.sum_range_succ]
  have hf1_cases : ∀ k : ℕ, P4493281106993097138.f1 (4 * k) = 7 * k ∧ P4493281106993097138.f1 (4 * k + 1) = 7 * k + 1 ∧ P4493281106993097138.f1 (4 * k + 2) = 7 * k + 5 ∧ P4493281106993097138.f1 (4 * k + 3) = 7 * k + 7 := by
    intro k
    induction k with
    | zero => simp [P4493281106993097138.f1, P4493281106993097138.f2, Finset.sum_range_succ]
    | succ k ih =>
      obtain ⟨h0, h1, h2, h3⟩ := ih
      have step1 : P4493281106993097138.f1 (4 * (k + 1)) = 7 * (k + 1) := by
        rw [show 4 * (k + 1) = (4 * k + 3) + 1 by ring, hf1_step, h3, hf2, show ((4 * k + 3) + 1) % 4 = 0 by omega] <;> norm_num <;> ring
      have step2 : P4493281106993097138.f1 (4 * (k + 1) + 1) = 7 * (k + 1) + 1 := by
        rw [show 4 * (k + 1) + 1 = (4 * (k + 1)) + 1 by ring, hf1_step, step1, hf2, show (4 * (k + 1) + 1) % 4 = 1 by omega] <;> norm_num <;> ring
      have step3 : P4493281106993097138.f1 (4 * (k + 1) + 2) = 7 * (k + 1) + 5 := by
        rw [show 4 * (k + 1) + 2 = (4 * (k + 1) + 1) + 1 by ring, hf1_step, step2, hf2, show ((4 * (k + 1) + 1) + 1) % 4 = 2 by omega] <;> norm_num <;> ring
      have step4 : P4493281106993097138.f1 (4 * (k + 1) + 3) = 7 * (k + 1) + 7 := by
        rw [show 4 * (k + 1) + 3 = (4 * (k + 1) + 2) + 1 by ring, hf1_step, step3, hf2, show ((4 * (k + 1) + 2) + 1) % 4 = 3 by omega] <;> norm_num <;> ring
      exact ⟨step1, step2, step3, step4⟩
  have hp_char : ∀ x : ℕ, (∀ j : ℕ, P4493281106993097138.f1 j ≠ x) ↔ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4 ∨ x % 7 = 6 := by
    intro x
    constructor
    · intro h
      have hr : x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4 ∨ x % 7 = 5 ∨ x % 7 = 6 := by omega
      have hx : x = 7 * (x / 7) + x % 7 := by omega
      rcases hr with hr | hr | hr | hr | hr | hr | hr
      · exfalso; apply h (4 * (x / 7)); rw [(hf1_cases (x / 7)).1]; omega
      · exfalso; apply h (4 * (x / 7) + 1); rw [(hf1_cases (x / 7)).2.1]; omega
      · exact Or.inl hr
      · exact Or.inr (Or.inl hr)
      · exact Or.inr (Or.inr (Or.inl hr))
      · exfalso; apply h (4 * (x / 7) + 2); rw [(hf1_cases (x / 7)).2.2.1]; omega
      · exact Or.inr (Or.inr (Or.inr hr))
    · intro h j hj
      have hr4 : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
      rcases hr4 with hr | hr | hr | hr
      · have e : j = 4 * (j / 4) := by omega
        have hf := (hf1_cases (j / 4)).1
        rw [e, hf] at hj; omega
      · have e : j = 4 * (j / 4) + 1 := by omega
        have hf := (hf1_cases (j / 4)).2.1
        rw [e, hf] at hj; omega
      · have e : j = 4 * (j / 4) + 2 := by omega
        have hf := (hf1_cases (j / 4)).2.2.1
        rw [e, hf] at hj; omega
      · have e : j = 4 * (j / 4) + 3 := by omega
        have hf := (hf1_cases (j / 4)).2.2.2
        rw [e, hf] at hj; omega
  have hcount : ∀ x : ℕ, Nat.count (fun x : ℕ => ∀ j : ℕ, P4493281106993097138.f1 j ≠ x) x = 4 * (x / 7) + (if x % 7 ≤ 2 then 0 else if x % 7 = 6 then 3 else x % 7 - 2) := by
    intro x
    induction x with
    | zero => simp
    | succ x ih =>
      have hr : x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4 ∨ x % 7 = 5 ∨ x % 7 = 6 := by omega
      have hmod : (x + 1) % 7 = if x % 7 = 6 then 0 else x % 7 + 1 := by split_ifs <;> omega
      have hdiv : (x + 1) / 7 = if x % 7 = 6 then x / 7 + 1 else x / 7 := by split_ifs <;> omega
      rw [Nat.count_succ, ih]
      rcases hr with hr | hr | hr | hr | hr | hr | hr <;> simp [hr, hmod, hdiv, hp_char x] <;> omega
  have hnth : ∀ n : ℕ, Nat.nth (fun x : ℕ => ∀ j : ℕ, P4493281106993097138.f1 j ≠ x) n = 7 * (n / 4) + (if n % 4 = 3 then 6 else n % 4 + 2) := by
    intro n
    have hr4 : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    have ht_p : ∀ j : ℕ, P4493281106993097138.f1 j ≠ 7 * (n / 4) + (if n % 4 = 3 then 6 else n % 4 + 2) := by
      apply (hp_char _).mpr
      rcases hr4 with hr | hr | hr | hr <;> simp [hr] <;> omega
    have hcount_t : Nat.count (fun x : ℕ => ∀ j : ℕ, P4493281106993097138.f1 j ≠ x) (7 * (n / 4) + (if n % 4 = 3 then 6 else n % 4 + 2)) = n := by
      rw [hcount]
      rcases hr4 with hr | hr | hr | hr <;> simp [hr] <;> omega
    have h := Nat.nth_count (p := fun x : ℕ => ∀ j : ℕ, P4493281106993097138.f1 j ≠ x) ht_p
    rw [hcount_t] at h
    exact h
  have hb : ∀ n : ℕ, P4089173670636868111.a n = ((7 * (n / 4) + (if n % 4 = 3 then 4 else n % 4) : ℕ) : ℤ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 5
      · interval_cases n <;> simp [P4089173670636868111.a, SequenceMachineLib.rec_of_lt] <;> norm_num
      · have hn5 : 5 ≤ n := by omega
        have hrec : P4089173670636868111.a n = P4089173670636868111.a (n - 1) + P4089173670636868111.a (n - 4) - P4089173670636868111.a (n - 5) := by
          have h := SequenceMachineLib.rec_of_le (α := ℤ) [(0 : ℤ), 1, 2, 4, 7] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := n) (by simpa using hn5)
          unfold P4089173670636868111.a
          rw [h]
          simp [show n - 1 < n by omega, show n - 4 < n by omega, show n - 5 < n by omega]
        rw [hrec, ih (n - 1) (by omega), ih (n - 4) (by omega), ih (n - 5) (by omega)]
        have hr : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
        rcases hr with hr | hr | hr | hr <;> push_cast <;> omega
  intro n
  have hA : A047351 (n + 1) = P4089173670636868111.a n := rfl
  rw [hA, hb n]
  simp only [P4493281106993097138.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
  rw [hnth n]
  have hr : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hr with hr | hr | hr | hr <;> simp [hr] <;> push_cast <;> omega
