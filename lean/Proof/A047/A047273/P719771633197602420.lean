import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[a(n-2)+6]` with `a(0)=2, a(1)=4` -/
theorem A047273.P719771633197602420.correct : A047273.P719771633197602420.Spec := by
  classical
  set C : ℕ → ℕ := fun n => 6 * (n / 4) +
    (if n % 4 = 0 then 0 else if n % 4 = 1 then 1 else if n % 4 = 2 then 3 else 5) with hCdef
  have hf0 : A047273.P719771633197602420.f1 0 = 2 := by
    simp [A047273.P719771633197602420.f1, SequenceMachineLib.rec_of_lt]
  have hf1 : A047273.P719771633197602420.f1 1 = 4 := by
    simp [A047273.P719771633197602420.f1, SequenceMachineLib.rec_of_lt]
  have hf_rec : ∀ k : ℕ, 2 ≤ k →
      A047273.P719771633197602420.f1 k =
        A047273.P719771633197602420.f1 (k - 2) + 6 := by
    intro k hk
    have hlt : k - 2 < k := by omega
    have h := @SequenceMachineLib.rec_of_le ℕ _ [2, 4]
      (fun n f1 => f1 (n - 2) + 6) k (by simpa using hk)
    simpa [A047273.P719771633197602420.f1, hlt] using h
  have hf : ∀ j : ℕ, A047273.P719771633197602420.f1 j =
      if j % 2 = 0 then 3 * j + 2 else 3 * j + 1 := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
        by_cases hj : j < 2
        · have hj01 : j = 0 ∨ j = 1 := by omega
          rcases hj01 with rfl | rfl
          · simp [hf0]
          · simp [hf1]
        · have hj2 : 2 ≤ j := by omega
          rw [hf_rec j hj2, ih (j - 2) (by omega)]
          have hmod : (j - 2) % 2 = j % 2 := by omega
          rw [hmod]
          split_ifs <;> omega
  have hp_iff : ∀ x : ℕ,
      (∀ j : ℕ, A047273.P719771633197602420.f1 j ≠ x) ↔
        x % 6 = 0 ∨ x % 6 = 1 ∨ x % 6 = 3 ∨ x % 6 = 5 := by
    intro x
    constructor
    · intro h
      by_cases h2 : x % 6 = 2
      · exfalso
        apply h ((x - 2) / 3)
        rw [hf]
        have hm : ((x - 2) / 3) % 2 = 0 := by omega
        rw [if_pos hm]
        omega
      · by_cases h4 : x % 6 = 4
        · exfalso
          apply h ((x - 1) / 3)
          rw [hf]
          have hm : ¬ ((x - 1) / 3) % 2 = 0 := by omega
          rw [if_neg hm]
          omega
        · omega
    · intro h j hj
      rw [hf j] at hj
      split_ifs at hj <;> omega
  have hpC : ∀ n : ℕ, ∀ j : ℕ,
      A047273.P719771633197602420.f1 j ≠ C n := by
    intro n
    rw [hp_iff (C n)]
    have hr : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases hr with hr | hr | hr | hr
    · have e : C n = 6 * (n / 4) + 0 := by simp [hCdef, hr]
      have hm : (C n) % 6 = 0 := by omega
      omega
    · have e : C n = 6 * (n / 4) + 1 := by simp [hCdef, hr]
      have hm : (C n) % 6 = 1 := by omega
      omega
    · have e : C n = 6 * (n / 4) + 3 := by simp [hCdef, hr]
      have hm : (C n) % 6 = 3 := by omega
      omega
    · have e : C n = 6 * (n / 4) + 5 := by simp [hCdef, hr]
      have hm : (C n) % 6 = 5 := by omega
      omega
  have hCge : ∀ n : ℕ, n ≤ C n := by
    intro n
    simp only [hCdef]
    split_ifs <;> omega
  have hcount : ∀ n : ℕ,
      Nat.count (fun x : ℕ => ∀ j : ℕ,
        A047273.P719771633197602420.f1 j ≠ x) (C n) = n := by
    intro n
    induction n with
    | zero => simp [hCdef, Nat.count]
    | succ n ih =>
        have hr : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
        rcases hr with hr | hr | hr | hr
        · have hm1 : (n + 1) % 4 = 1 := by omega
          have hd1 : (n + 1) / 4 = n / 4 := by omega
          have e0 : C n = 6 * (n / 4) + 0 := by simp [hCdef, hr]
          have e1a : C (n + 1) = 6 * ((n + 1) / 4) + 1 := by simp [hCdef, hm1]
          have e1 : C (n + 1) = C n + 1 := by omega
          rw [e1, Nat.count_succ, ih]
          simp [hpC n]
        · have hm1 : (n + 1) % 4 = 2 := by omega
          have hd1 : (n + 1) / 4 = n / 4 := by omega
          have e0 : C n = 6 * (n / 4) + 1 := by simp [hCdef, hr]
          have e1a : C (n + 1) = 6 * ((n + 1) / 4) + 3 := by simp [hCdef, hm1]
          have e1 : C (n + 1) = C n + 2 := by omega
          have hnot : ¬ (∀ j : ℕ,
              A047273.P719771633197602420.f1 j ≠ C n + 1) := by
            rw [hp_iff (C n + 1)]
            have hm : (C n + 1) % 6 = 2 := by omega
            omega
          have e2 : C n + 2 = (C n + 1) + 1 := by omega
          rw [e1, e2, Nat.count_succ, Nat.count_succ, ih]
          simp [hpC n, hnot]
        · have hm1 : (n + 1) % 4 = 3 := by omega
          have hd1 : (n + 1) / 4 = n / 4 := by omega
          have e0 : C n = 6 * (n / 4) + 3 := by simp [hCdef, hr]
          have e1a : C (n + 1) = 6 * ((n + 1) / 4) + 5 := by simp [hCdef, hm1]
          have e1 : C (n + 1) = C n + 2 := by omega
          have hnot : ¬ (∀ j : ℕ,
              A047273.P719771633197602420.f1 j ≠ C n + 1) := by
            rw [hp_iff (C n + 1)]
            have hm : (C n + 1) % 6 = 4 := by omega
            omega
          have e2 : C n + 2 = (C n + 1) + 1 := by omega
          rw [e1, e2, Nat.count_succ, Nat.count_succ, ih]
          simp [hpC n, hnot]
        · have hm1 : (n + 1) % 4 = 0 := by omega
          have hd1 : (n + 1) / 4 = n / 4 + 1 := by omega
          have e0 : C n = 6 * (n / 4) + 5 := by simp [hCdef, hr]
          have e1a : C (n + 1) = 6 * ((n + 1) / 4) + 0 := by simp [hCdef, hm1]
          have e1 : C (n + 1) = C n + 1 := by omega
          rw [e1, Nat.count_succ, ih]
          simp [hpC n]
  have haC : ∀ n : ℕ, A047273.P719771633197602420.a n = C n := by
    intro n
    have hnth : A047273.P719771633197602420.a n =
        Nat.nth (fun x : ℕ => ∀ j : ℕ,
          A047273.P719771633197602420.f1 j ≠ x) n := by
      simp [A047273.P719771633197602420.a, SequenceMachineLib.nth_eq]
    rw [hnth]
    have h : Nat.nth (fun x : ℕ => ∀ j : ℕ,
          A047273.P719771633197602420.f1 j ≠ x)
        (Nat.count (fun x : ℕ => ∀ j : ℕ,
          A047273.P719771633197602420.f1 j ≠ x) (C n)) = C n :=
      Nat.nth_count (hpC n)
    rw [hcount n] at h
    exact h
  have hB0 : A047273.P5050912492785340480.a 0 = 0 := by
    simp [A047273.P5050912492785340480.a, SequenceMachineLib.rec_of_lt]
  have hB1 : A047273.P5050912492785340480.a 1 = 1 := by
    simp [A047273.P5050912492785340480.a, SequenceMachineLib.rec_of_lt]
  have hB2 : A047273.P5050912492785340480.a 2 = 3 := by
    simp [A047273.P5050912492785340480.a, SequenceMachineLib.rec_of_lt]
  have hB3 : A047273.P5050912492785340480.a 3 = 5 := by
    simp [A047273.P5050912492785340480.a, SequenceMachineLib.rec_of_lt]
  have hB_rec : ∀ k : ℕ, 4 ≤ k →
      A047273.P5050912492785340480.a k =
        2 * A047273.P5050912492785340480.a (k - 1) -
        2 * A047273.P5050912492785340480.a (k - 2) +
        2 * A047273.P5050912492785340480.a (k - 3) -
        A047273.P5050912492785340480.a (k - 4) := by
    intro k hk
    have h1 : k - 1 < k := by omega
    have h2 : k - 2 < k := by omega
    have h3 : k - 3 < k := by omega
    have h4 : k - 4 < k := by omega
    have h := @SequenceMachineLib.rec_of_le ℤ _ [0, 1, 3, 5]
      (fun n a => 2 * a (n - 1) - 2 * a (n - 2) + 2 * a (n - 3) - a (n - 4))
      k (by simpa using hk)
    simpa [A047273.P5050912492785340480.a, h1, h2, h3, h4] using h
  have hB : ∀ n : ℕ, A047273.P5050912492785340480.a n = (C n : ℤ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
        by_cases hn : n < 4
        · have hn4 : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
          rcases hn4 with rfl | rfl | rfl | rfl
          · simp [hB0, hCdef]
          · simp [hB1, hCdef]
          · simp [hB2, hCdef]
          · simp [hB3, hCdef]
        · have hn4 : 4 ≤ n := by omega
          rw [hB_rec n hn4, ih (n - 1) (by omega), ih (n - 2) (by omega),
            ih (n - 3) (by omega), ih (n - 4) (by omega)]
          have hr : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
          rcases hr with hr | hr | hr | hr
          · have hm1 : (n - 1) % 4 = 3 := by omega
            have hd1 : (n - 1) / 4 = n / 4 - 1 := by omega
            have hm2 : (n - 2) % 4 = 2 := by omega
            have hd2 : (n - 2) / 4 = n / 4 - 1 := by omega
            have hm3 : (n - 3) % 4 = 1 := by omega
            have hd3 : (n - 3) / 4 = n / 4 - 1 := by omega
            have hm4 : (n - 4) % 4 = 0 := by omega
            have hd4 : (n - 4) / 4 = n / 4 - 1 := by omega
            have e0 : C n = 6 * (n / 4) + 0 := by simp [hCdef, hr]
            have e1 : C (n - 1) = 6 * (n / 4 - 1) + 5 := by simp [hCdef, hm1, hd1]
            have e2 : C (n - 2) = 6 * (n / 4 - 1) + 3 := by simp [hCdef, hm2, hd2]
            have e3 : C (n - 3) = 6 * (n / 4 - 1) + 1 := by simp [hCdef, hm3, hd3]
            have e4 : C (n - 4) = 6 * (n / 4 - 1) + 0 := by simp [hCdef, hm4, hd4]
            rw [e0, e1, e2, e3, e4]
            omega
          · have hm1 : (n - 1) % 4 = 0 := by omega
            have hd1 : (n - 1) / 4 = n / 4 := by omega
            have hm2 : (n - 2) % 4 = 3 := by omega
            have hd2 : (n - 2) / 4 = n / 4 - 1 := by omega
            have hm3 : (n - 3) % 4 = 2 := by omega
            have hd3 : (n - 3) / 4 = n / 4 - 1 := by omega
            have hm4 : (n - 4) % 4 = 1 := by omega
            have hd4 : (n - 4) / 4 = n / 4 - 1 := by omega
            have e0 : C n = 6 * (n / 4) + 1 := by simp [hCdef, hr]
            have e1 : C (n - 1) = 6 * (n / 4) + 0 := by simp [hCdef, hm1, hd1]
            have e2 : C (n - 2) = 6 * (n / 4 - 1) + 5 := by simp [hCdef, hm2, hd2]
            have e3 : C (n - 3) = 6 * (n / 4 - 1) + 3 := by simp [hCdef, hm3, hd3]
            have e4 : C (n - 4) = 6 * (n / 4 - 1) + 1 := by simp [hCdef, hm4, hd4]
            rw [e0, e1, e2, e3, e4]
            omega
          · have hm1 : (n - 1) % 4 = 1 := by omega
            have hd1 : (n - 1) / 4 = n / 4 := by omega
            have hm2 : (n - 2) % 4 = 0 := by omega
            have hd2 : (n - 2) / 4 = n / 4 := by omega
            have hm3 : (n - 3) % 4 = 3 := by omega
            have hd3 : (n - 3) / 4 = n / 4 - 1 := by omega
            have hm4 : (n - 4) % 4 = 2 := by omega
            have hd4 : (n - 4) / 4 = n / 4 - 1 := by omega
            have e0 : C n = 6 * (n / 4) + 3 := by simp [hCdef, hr]
            have e1 : C (n - 1) = 6 * (n / 4) + 1 := by simp [hCdef, hm1, hd1]
            have e2 : C (n - 2) = 6 * (n / 4) + 0 := by simp [hCdef, hm2, hd2]
            have e3 : C (n - 3) = 6 * (n / 4 - 1) + 5 := by simp [hCdef, hm3, hd3]
            have e4 : C (n - 4) = 6 * (n / 4 - 1) + 3 := by simp [hCdef, hm4, hd4]
            rw [e0, e1, e2, e3, e4]
            omega
          · have hm1 : (n - 1) % 4 = 2 := by omega
            have hd1 : (n - 1) / 4 = n / 4 := by omega
            have hm2 : (n - 2) % 4 = 1 := by omega
            have hd2 : (n - 2) / 4 = n / 4 := by omega
            have hm3 : (n - 3) % 4 = 0 := by omega
            have hd3 : (n - 3) / 4 = n / 4 := by omega
            have hm4 : (n - 4) % 4 = 3 := by omega
            have hd4 : (n - 4) / 4 = n / 4 - 1 := by omega
            have e0 : C n = 6 * (n / 4) + 5 := by simp [hCdef, hr]
            have e1 : C (n - 1) = 6 * (n / 4) + 3 := by simp [hCdef, hm1, hd1]
            have e2 : C (n - 2) = 6 * (n / 4) + 1 := by simp [hCdef, hm2, hd2]
            have e3 : C (n - 3) = 6 * (n / 4) + 0 := by simp [hCdef, hm3, hd3]
            have e4 : C (n - 4) = 6 * (n / 4 - 1) + 5 := by simp [hCdef, hm4, hd4]
            rw [e0, e1, e2, e3, e4]
            omega
  intro n
  rw [haC n, ← hB n]
  simp [A047273]
