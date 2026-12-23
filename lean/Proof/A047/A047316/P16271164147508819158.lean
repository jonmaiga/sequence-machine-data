import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[∑[gcd(2, n)²]-3+n]` -/
theorem A047316.P16271164147508819158.correct : A047316.P16271164147508819158.Spec := by
  classical
  have hf2even : ∀ k : ℕ, P16271164147508819158.f2 (2 * k) = 4 := by
    intro k
    have hg : Nat.gcd 2 (2 * k) = 2 := by
      rw [Nat.gcd_rec]
      have hm : (2 * k) % 2 = 0 := by omega
      rw [hm]
      simp
    simp [P16271164147508819158.f2, SequenceMachineLib.memo_apply, hg]
  have hf2odd : ∀ k : ℕ, P16271164147508819158.f2 (2 * k + 1) = 1 := by
    intro k
    have hg : Nat.gcd 2 (2 * k + 1) = 1 := by
      rw [Nat.gcd_rec]
      have hm : (2 * k + 1) % 2 = 1 := by omega
      rw [hm]
      simp
    simp [P16271164147508819158.f2, SequenceMachineLib.memo_apply, hg]
  have hf1succ : ∀ n : ℕ, P16271164147508819158.f1 (n + 1) =
      P16271164147508819158.f1 n + (P16271164147508819158.f2 (n + 1) : ℤ) + 1 := by
    intro n
    simp only [P16271164147508819158.f1, SequenceMachineLib.memo_apply]
    rw [Finset.sum_range_succ]
    push_cast
    ring
  have hf10 : P16271164147508819158.f1 0 = 1 := by
    have h2 := hf2even 0
    simp [P16271164147508819158.f1, SequenceMachineLib.memo_apply,
      Finset.sum_range_succ, h2]
  have hf1pair : ∀ k : ℕ, P16271164147508819158.f1 (2 * k) = 7 * (k : ℤ) + 1 ∧
      P16271164147508819158.f1 (2 * k + 1) = 7 * (k : ℤ) + 3 := by
    intro k
    induction k with
    | zero =>
      constructor
      · simp [hf10]
      · norm_num [hf1succ 0, hf10, hf2odd 0]
    | succ k ih =>
      obtain ⟨ih0, ih1⟩ := ih
      have hfirst : P16271164147508819158.f1 (2 * (k + 1)) =
          7 * ((k + 1 : ℕ) : ℤ) + 1 := by
        have hidx : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
        rw [hidx, hf1succ (2 * k + 1), ih1]
        have h2idx : 2 * k + 1 + 1 = 2 * (k + 1) := by ring
        rw [h2idx, hf2even (k + 1)]
        push_cast; ring
      constructor
      · exact hfirst
      · rw [hf1succ (2 * (k + 1)), hfirst, hf2odd (k + 1)]
        push_cast; ring
  have hp_iff : ∀ x : ℕ, (∀ j, P16271164147508819158.f1 j ≠ (x : ℤ)) ↔
      (x % 7 = 0 ∨ x % 7 = 2 ∨ x % 7 = 4 ∨ x % 7 = 5 ∨ x % 7 = 6) := by
    intro x
    constructor
    · intro h
      by_contra hcon
      have h0 : x % 7 ≠ 0 := fun hh => hcon (Or.inl hh)
      have h2 : x % 7 ≠ 2 := fun hh => hcon (Or.inr (Or.inl hh))
      have h4 : x % 7 ≠ 4 := fun hh => hcon (Or.inr (Or.inr (Or.inl hh)))
      have h5 : x % 7 ≠ 5 := fun hh => hcon (Or.inr (Or.inr (Or.inr (Or.inl hh))))
      have h6 : x % 7 ≠ 6 := fun hh => hcon (Or.inr (Or.inr (Or.inr (Or.inr hh))))
      have hlt : x % 7 < 7 := Nat.mod_lt x (by norm_num)
      have hcases : x % 7 = 1 ∨ x % 7 = 3 := by omega
      rcases hcases with hm | hm
      · have hxeq : x = 7 * (x / 7) + 1 := by omega
        exact h (2 * (x / 7)) (by
          rw [(hf1pair (x / 7)).1]
          exact_mod_cast hxeq.symm)
      · have hxeq : x = 7 * (x / 7) + 3 := by omega
        exact h (2 * (x / 7) + 1) (by
          rw [(hf1pair (x / 7)).2]
          exact_mod_cast hxeq.symm)
    · intro hmod j hj
      have hjcases : j = 2 * (j / 2) ∨ j = 2 * (j / 2) + 1 := by omega
      rcases hjcases with hjcase | hjcase
      · rw [hjcase, (hf1pair (j / 2)).1] at hj
        have hnat : 7 * (j / 2) + 1 = x := by exact_mod_cast hj
        have hm : x % 7 = 1 := by omega
        rcases hmod with h | h | h | h | h <;> omega
      · rw [hjcase, (hf1pair (j / 2)).2] at hj
        have hnat : 7 * (j / 2) + 3 = x := by exact_mod_cast hj
        have hm : x % 7 = 3 := by omega
        rcases hmod with h | h | h | h | h <;> omega
  have hpE : ∀ n : ℕ,
      (7 * (n / 5) + (if n % 5 = 0 then 0 else if n % 5 = 1 then 2 else
        if n % 5 = 2 then 4 else if n % 5 = 3 then 5 else 6)) % 7 = 0 ∨
      (7 * (n / 5) + (if n % 5 = 0 then 0 else if n % 5 = 1 then 2 else
        if n % 5 = 2 then 4 else if n % 5 = 3 then 5 else 6)) % 7 = 2 ∨
      (7 * (n / 5) + (if n % 5 = 0 then 0 else if n % 5 = 1 then 2 else
        if n % 5 = 2 then 4 else if n % 5 = 3 then 5 else 6)) % 7 = 4 ∨
      (7 * (n / 5) + (if n % 5 = 0 then 0 else if n % 5 = 1 then 2 else
        if n % 5 = 2 then 4 else if n % 5 = 3 then 5 else 6)) % 7 = 5 ∨
      (7 * (n / 5) + (if n % 5 = 0 then 0 else if n % 5 = 1 then 2 else
        if n % 5 = 2 then 4 else if n % 5 = 3 then 5 else 6)) % 7 = 6 := by
    intro n
    have hlt : n % 5 < 5 := Nat.mod_lt n (by norm_num)
    have hcases : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
    rcases hcases with hm | hm | hm | hm | hm
    · have hE : (7 * (n / 5) + (if n % 5 = 0 then 0 else if n % 5 = 1 then 2 else
        if n % 5 = 2 then 4 else if n % 5 = 3 then 5 else 6)) = 7 * (n / 5) := by
        simp [hm]
      rw [hE]
      have hmod : (7 * (n / 5)) % 7 = 0 := by omega
      rw [hmod]; norm_num
    · have hE : (7 * (n / 5) + (if n % 5 = 0 then 0 else if n % 5 = 1 then 2 else
        if n % 5 = 2 then 4 else if n % 5 = 3 then 5 else 6)) = 7 * (n / 5) + 2 := by
        simp [hm]
      rw [hE]
      have hmod : (7 * (n / 5) + 2) % 7 = 2 := by omega
      rw [hmod]; norm_num
    · have hE : (7 * (n / 5) + (if n % 5 = 0 then 0 else if n % 5 = 1 then 2 else
        if n % 5 = 2 then 4 else if n % 5 = 3 then 5 else 6)) = 7 * (n / 5) + 4 := by
        simp [hm]
      rw [hE]
      have hmod : (7 * (n / 5) + 4) % 7 = 4 := by omega
      rw [hmod]; norm_num
    · have hE : (7 * (n / 5) + (if n % 5 = 0 then 0 else if n % 5 = 1 then 2 else
        if n % 5 = 2 then 4 else if n % 5 = 3 then 5 else 6)) = 7 * (n / 5) + 5 := by
        simp [hm]
      rw [hE]
      have hmod : (7 * (n / 5) + 5) % 7 = 5 := by omega
      rw [hmod]; norm_num
    · have hE : (7 * (n / 5) + (if n % 5 = 0 then 0 else if n % 5 = 1 then 2 else
        if n % 5 = 2 then 4 else if n % 5 = 3 then 5 else 6)) = 7 * (n / 5) + 6 := by
        simp [hm]
      rw [hE]
      have hmod : (7 * (n / 5) + 6) % 7 = 6 := by omega
      rw [hmod]; norm_num
  have count_step1 : ∀ m : ℕ, (m % 7 = 0 ∨ m % 7 = 2 ∨ m % 7 = 4 ∨ m % 7 = 5 ∨ m % 7 = 6) →
      Nat.count (fun x : ℕ => x % 7 = 0 ∨ x % 7 = 2 ∨ x % 7 = 4 ∨ x % 7 = 5 ∨ x % 7 = 6) (m + 1) =
      Nat.count (fun x : ℕ => x % 7 = 0 ∨ x % 7 = 2 ∨ x % 7 = 4 ∨ x % 7 = 5 ∨ x % 7 = 6) m + 1 := by
    intro m hm
    rw [Nat.count_succ]
    simp [hm]
  have count_step2 : ∀ m : ℕ, (m % 7 = 0 ∨ m % 7 = 2 ∨ m % 7 = 4 ∨ m % 7 = 5 ∨ m % 7 = 6) →
      ¬ ((m + 1) % 7 = 0 ∨ (m + 1) % 7 = 2 ∨ (m + 1) % 7 = 4 ∨ (m + 1) % 7 = 5 ∨ (m + 1) % 7 = 6) →
      Nat.count (fun x : ℕ => x % 7 = 0 ∨ x % 7 = 2 ∨ x % 7 = 4 ∨ x % 7 = 5 ∨ x % 7 = 6) (m + 2) =
      Nat.count (fun x : ℕ => x % 7 = 0 ∨ x % 7 = 2 ∨ x % 7 = 4 ∨ x % 7 = 5 ∨ x % 7 = 6) m + 1 := by
    intro m hm hm1
    have h2 : m + 2 = (m + 1) + 1 := by ring
    rw [h2, Nat.count_succ, Nat.count_succ]
    simp [hm, hm1]
  have hcount : ∀ n : ℕ, Nat.count
      (fun x : ℕ => x % 7 = 0 ∨ x % 7 = 2 ∨ x % 7 = 4 ∨ x % 7 = 5 ∨ x % 7 = 6)
      (7 * (n / 5) + (if n % 5 = 0 then 0 else if n % 5 = 1 then 2 else
        if n % 5 = 2 then 4 else if n % 5 = 3 then 5 else 6)) = n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hlt : n % 5 < 5 := Nat.mod_lt n (by norm_num)
      have hcases : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
      rcases hcases with hm | hm | hm | hm | hm
      · have hEn : (7 * (n / 5) + (if n % 5 = 0 then 0 else if n % 5 = 1 then 2 else
          if n % 5 = 2 then 4 else if n % 5 = 3 then 5 else 6)) = 7 * (n / 5) := by
          simp [hm]
        have hm1 : (n + 1) % 5 = 1 := by omega
        have hd1 : (n + 1) / 5 = n / 5 := by omega
        have hEnext : (7 * ((n + 1) / 5) + (if (n + 1) % 5 = 0 then 0 else
          if (n + 1) % 5 = 1 then 2 else if (n + 1) % 5 = 2 then 4 else
          if (n + 1) % 5 = 3 then 5 else 6)) = 7 * (n / 5) + 2 := by
          simp [hm1, hd1]
        have hnextEq : (7 * ((n + 1) / 5) + (if (n + 1) % 5 = 0 then 0 else
          if (n + 1) % 5 = 1 then 2 else if (n + 1) % 5 = 2 then 4 else
          if (n + 1) % 5 = 3 then 5 else 6)) =
          (7 * (n / 5) + (if n % 5 = 0 then 0 else if n % 5 = 1 then 2 else
          if n % 5 = 2 then 4 else if n % 5 = 3 then 5 else 6)) + 2 := by
          rw [hEn, hEnext]
        have hmid : ¬ (((7 * (n / 5) + (if n % 5 = 0 then 0 else if n % 5 = 1 then 2 else
          if n % 5 = 2 then 4 else if n % 5 = 3 then 5 else 6)) + 1) % 7 = 0 ∨
          ((7 * (n / 5) + (if n % 5 = 0 then 0 else if n % 5 = 1 then 2 else
          if n % 5 = 2 then 4 else if n % 5 = 3 then 5 else 6)) + 1) % 7 = 2 ∨
          ((7 * (n / 5) + (if n % 5 = 0 then 0 else if n % 5 = 1 then 2 else
          if n % 5 = 2 then 4 else if n % 5 = 3 then 5 else 6)) + 1) % 7 = 4 ∨
          ((7 * (n / 5) + (if n % 5 = 0 then 0 else if n % 5 = 1 then 2 else
          if n % 5 = 2 then 4 else if n % 5 = 3 then 5 else 6)) + 1) % 7 = 5 ∨
          ((7 * (n / 5) + (if n % 5 = 0 then 0 else if n % 5 = 1 then 2 else
          if n % 5 = 2 then 4 else if n % 5 = 3 then 5 else 6)) + 1) % 7 = 6) := by
          rw [hEn]
          have hmod : (7 * (n / 5) + 1) % 7 = 1 := by omega
          rw [hmod]; norm_num
        rw [hnextEq, count_step2 _ (hpE n) hmid, ih]
      · have hEn : (7 * (n / 5) + (if n % 5 = 0 then 0 else if n % 5 = 1 then 2 else
          if n % 5 = 2 then 4 else if n % 5 = 3 then 5 else 6)) = 7 * (n / 5) + 2 := by
          simp [hm]
        have hm1 : (n + 1) % 5 = 2 := by omega
        have hd1 : (n + 1) / 5 = n / 5 := by omega
        have hEnext : (7 * ((n + 1) / 5) + (if (n + 1) % 5 = 0 then 0 else
          if (n + 1) % 5 = 1 then 2 else if (n + 1) % 5 = 2 then 4 else
          if (n + 1) % 5 = 3 then 5 else 6)) = 7 * (n / 5) + 4 := by
          simp [hm1, hd1]
        have hnextEq : (7 * ((n + 1) / 5) + (if (n + 1) % 5 = 0 then 0 else
          if (n + 1) % 5 = 1 then 2 else if (n + 1) % 5 = 2 then 4 else
          if (n + 1) % 5 = 3 then 5 else 6)) =
          (7 * (n / 5) + (if n % 5 = 0 then 0 else if n % 5 = 1 then 2 else
          if n % 5 = 2 then 4 else if n % 5 = 3 then 5 else 6)) + 2 := by
          rw [hEn, hEnext]
        have hmid : ¬ (((7 * (n / 5) + (if n % 5 = 0 then 0 else if n % 5 = 1 then 2 else
          if n % 5 = 2 then 4 else if n % 5 = 3 then 5 else 6)) + 1) % 7 = 0 ∨
          ((7 * (n / 5) + (if n % 5 = 0 then 0 else if n % 5 = 1 then 2 else
          if n % 5 = 2 then 4 else if n % 5 = 3 then 5 else 6)) + 1) % 7 = 2 ∨
          ((7 * (n / 5) + (if n % 5 = 0 then 0 else if n % 5 = 1 then 2 else
          if n % 5 = 2 then 4 else if n % 5 = 3 then 5 else 6)) + 1) % 7 = 4 ∨
          ((7 * (n / 5) + (if n % 5 = 0 then 0 else if n % 5 = 1 then 2 else
          if n % 5 = 2 then 4 else if n % 5 = 3 then 5 else 6)) + 1) % 7 = 5 ∨
          ((7 * (n / 5) + (if n % 5 = 0 then 0 else if n % 5 = 1 then 2 else
          if n % 5 = 2 then 4 else if n % 5 = 3 then 5 else 6)) + 1) % 7 = 6) := by
          rw [hEn]
          have hmod : (7 * (n / 5) + 2 + 1) % 7 = 3 := by omega
          rw [hmod]; norm_num
        rw [hnextEq, count_step2 _ (hpE n) hmid, ih]
      · have hEn : (7 * (n / 5) + (if n % 5 = 0 then 0 else if n % 5 = 1 then 2 else
          if n % 5 = 2 then 4 else if n % 5 = 3 then 5 else 6)) = 7 * (n / 5) + 4 := by
          simp [hm]
        have hm1 : (n + 1) % 5 = 3 := by omega
        have hd1 : (n + 1) / 5 = n / 5 := by omega
        have hEnext : (7 * ((n + 1) / 5) + (if (n + 1) % 5 = 0 then 0 else
          if (n + 1) % 5 = 1 then 2 else if (n + 1) % 5 = 2 then 4 else
          if (n + 1) % 5 = 3 then 5 else 6)) = 7 * (n / 5) + 5 := by
          simp [hm1, hd1]
        have hnextEq : (7 * ((n + 1) / 5) + (if (n + 1) % 5 = 0 then 0 else
          if (n + 1) % 5 = 1 then 2 else if (n + 1) % 5 = 2 then 4 else
          if (n + 1) % 5 = 3 then 5 else 6)) =
          (7 * (n / 5) + (if n % 5 = 0 then 0 else if n % 5 = 1 then 2 else
          if n % 5 = 2 then 4 else if n % 5 = 3 then 5 else 6)) + 1 := by
          rw [hEn, hEnext]
        rw [hnextEq, count_step1 _ (hpE n), ih]
      · have hEn : (7 * (n / 5) + (if n % 5 = 0 then 0 else if n % 5 = 1 then 2 else
          if n % 5 = 2 then 4 else if n % 5 = 3 then 5 else 6)) = 7 * (n / 5) + 5 := by
          simp [hm]
        have hm1 : (n + 1) % 5 = 4 := by omega
        have hd1 : (n + 1) / 5 = n / 5 := by omega
        have hEnext : (7 * ((n + 1) / 5) + (if (n + 1) % 5 = 0 then 0 else
          if (n + 1) % 5 = 1 then 2 else if (n + 1) % 5 = 2 then 4 else
          if (n + 1) % 5 = 3 then 5 else 6)) = 7 * (n / 5) + 6 := by
          simp [hm1, hd1]
        have hnextEq : (7 * ((n + 1) / 5) + (if (n + 1) % 5 = 0 then 0 else
          if (n + 1) % 5 = 1 then 2 else if (n + 1) % 5 = 2 then 4 else
          if (n + 1) % 5 = 3 then 5 else 6)) =
          (7 * (n / 5) + (if n % 5 = 0 then 0 else if n % 5 = 1 then 2 else
          if n % 5 = 2 then 4 else if n % 5 = 3 then 5 else 6)) + 1 := by
          rw [hEn, hEnext]
        rw [hnextEq, count_step1 _ (hpE n), ih]
      · have hEn : (7 * (n / 5) + (if n % 5 = 0 then 0 else if n % 5 = 1 then 2 else
          if n % 5 = 2 then 4 else if n % 5 = 3 then 5 else 6)) = 7 * (n / 5) + 6 := by
          simp [hm]
        have hm1 : (n + 1) % 5 = 0 := by omega
        have hd1 : (n + 1) / 5 = n / 5 + 1 := by omega
        have hEnext : (7 * ((n + 1) / 5) + (if (n + 1) % 5 = 0 then 0 else
          if (n + 1) % 5 = 1 then 2 else if (n + 1) % 5 = 2 then 4 else
          if (n + 1) % 5 = 3 then 5 else 6)) = 7 * (n / 5 + 1) := by
          simp [hm1, hd1]
        have hnextEq : (7 * ((n + 1) / 5) + (if (n + 1) % 5 = 0 then 0 else
          if (n + 1) % 5 = 1 then 2 else if (n + 1) % 5 = 2 then 4 else
          if (n + 1) % 5 = 3 then 5 else 6)) =
          (7 * (n / 5) + (if n % 5 = 0 then 0 else if n % 5 = 1 then 2 else
          if n % 5 = 2 then 4 else if n % 5 = 3 then 5 else 6)) + 1 := by
          rw [hEn, hEnext]; ring
        rw [hnextEq, count_step1 _ (hpE n), ih]
  have hnthE : ∀ n : ℕ, Nat.nth
      (fun x : ℕ => x % 7 = 0 ∨ x % 7 = 2 ∨ x % 7 = 4 ∨ x % 7 = 5 ∨ x % 7 = 6) n =
      (7 * (n / 5) + (if n % 5 = 0 then 0 else if n % 5 = 1 then 2 else
        if n % 5 = 2 then 4 else if n % 5 = 3 then 5 else 6)) := by
    intro n
    have h := Nat.nth_count (p := fun x : ℕ => x % 7 = 0 ∨ x % 7 = 2 ∨ x % 7 = 4 ∨ x % 7 = 5 ∨ x % 7 = 6) (hpE n)
    rw [hcount n] at h
    exact h
  have nth_congr : ∀ {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q],
      p = q → ∀ k : ℕ, Nat.nth p k = Nat.nth q k := by
    intro p q _ _ hpq k
    subst hpq
    congr
  have hp_eq : (fun x : ℕ => ∀ j, P16271164147508819158.f1 j ≠ (x : ℤ)) =
      (fun x : ℕ => x % 7 = 0 ∨ x % 7 = 2 ∨ x % 7 = 4 ∨ x % 7 = 5 ∨ x % 7 = 6) := by
    funext x
    exact propext (hp_iff x)
  have haE : ∀ n : ℕ, P16271164147508819158.a n =
      (7 * (n / 5) + (if n % 5 = 0 then 0 else if n % 5 = 1 then 2 else
        if n % 5 = 2 then 4 else if n % 5 = 3 then 5 else 6)) := by
    intro n
    simp only [P16271164147508819158.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
    calc Nat.nth (fun x : ℕ => ∀ j, P16271164147508819158.f1 j ≠ (x : ℤ)) n =
        Nat.nth (fun x : ℕ => x % 7 = 0 ∨ x % 7 = 2 ∨ x % 7 = 4 ∨ x % 7 = 5 ∨ x % 7 = 6) n :=
        nth_congr hp_eq n
      _ = (7 * (n / 5) + (if n % 5 = 0 then 0 else if n % 5 = 1 then 2 else
          if n % 5 = 2 then 4 else if n % 5 = 3 then 5 else 6)) := hnthE n
  have hBdef : ∀ n : ℕ, P10320612692205538692.a n =
      SequenceMachineLib.ogf [0, 2, 2, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] n := by
    intro n
    simp [P10320612692205538692.a, SequenceMachineLib.memo_apply]
  have ho0 : SequenceMachineLib.ogf [0, 2, 2, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 0 = 0 := by
    rw [SequenceMachineLib.ogf_zero]; rfl
  have ho1 : SequenceMachineLib.ogf [0, 2, 2, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 1 = 2 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, ho0]
  have ho2 : SequenceMachineLib.ogf [0, 2, 2, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 2 = 4 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, ho0, ho1]
  have ho3 : SequenceMachineLib.ogf [0, 2, 2, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 3 = 5 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, ho0, ho1, ho2]
  have ho4 : SequenceMachineLib.ogf [0, 2, 2, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 4 = 6 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, ho0, ho1, ho2, ho3]
  have ho5 : SequenceMachineLib.ogf [0, 2, 2, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 5 = 7 := by
    rw [SequenceMachineLib.ogf_apply]
    norm_num [Finset.sum_range_succ, ho0, ho1, ho2, ho3, ho4]
  have hrec : ∀ m : ℕ, 6 ≤ m →
      SequenceMachineLib.ogf [0, 2, 2, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] m =
      SequenceMachineLib.ogf [0, 2, 2, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] (m - 1) +
      SequenceMachineLib.ogf [0, 2, 2, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] (m - 5) -
      SequenceMachineLib.ogf [0, 2, 2, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] (m - 6) := by
    intro m hm
    have hnumlen : ([0, 2, 2, 1, 1, 1] : List ℤ).length ≤ m := by
      have hlen : ([0, 2, 2, 1, 1, 1] : List ℤ).length = 6 := rfl
      omega
    have hdenlen : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).length ≤ m + 1 := by
      have hlen : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).length = 7 := rfl
      omega
    rw [SequenceMachineLib.ogf_eq_lags _ _ m hnumlen hdenlen]
    norm_num [Finset.sum_range_succ]; ring
  have hstep5 : ∀ n : ℕ,
      SequenceMachineLib.ogf [0, 2, 2, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] (n + 5) =
      SequenceMachineLib.ogf [0, 2, 2, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] n + 7 := by
    intro n
    induction n with
    | zero => simp [ho0, ho5]
    | succ n ih =>
      have hm := hrec (n + 6) (by omega)
      have e1 : n + 6 - 1 = n + 5 := by omega
      have e5 : n + 6 - 5 = n + 1 := by omega
      have e6 : n + 6 - 6 = n := by omega
      rw [e1, e5, e6] at hm
      have hidx : n + 1 + 5 = n + 6 := by ring
      rw [hidx, hm, ih]; ring
  have hBblock : ∀ q r : ℕ, r < 5 → P10320612692205538692.a (5 * q + r) =
      7 * (q : ℤ) + (if r = 0 then 0 else if r = 1 then 2 else
        if r = 2 then 4 else if r = 3 then 5 else 6) := by
    intro q
    induction q with
    | zero =>
      intro r hr
      interval_cases r <;> norm_num [hBdef, ho0, ho1, ho2, ho3, ho4]
    | succ q ih =>
      intro r hr
      have hidx : 5 * (q + 1) + r = (5 * q + r) + 5 := by ring
      rw [hidx, hBdef ((5 * q + r) + 5), hstep5 (5 * q + r), ← hBdef (5 * q + r), ih r hr]
      push_cast; ring
  have hBE : ∀ n : ℕ, ((7 * (n / 5) + (if n % 5 = 0 then 0 else if n % 5 = 1 then 2 else
      if n % 5 = 2 then 4 else if n % 5 = 3 then 5 else 6) : ℕ) : ℤ) =
      P10320612692205538692.a n := by
    intro n
    have h := hBblock (n / 5) (n % 5) (Nat.mod_lt n (by norm_num))
    have hidx : 5 * (n / 5) + n % 5 = n := by omega
    rw [hidx] at h
    have hlt : n % 5 < 5 := Nat.mod_lt n (by norm_num)
    have hcases : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
    rcases hcases with hm | hm | hm | hm | hm <;> simp [hm] at h ⊢ <;> exact h.symm
  intro n
  simp only [A047316, Nat.add_sub_cancel]
  rw [haE n]
  exact hBE n
