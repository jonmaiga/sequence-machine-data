import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[7+a(n-2)]` with `a(0)=3, a(1)=6` -/
theorem A047381.P18178518989477121008.correct : A047381.P18178518989477121008.Spec := by
  classical
  intro n
  have hf0 : A047381.P18178518989477121008.f1 0 = 3 := by
    simp [A047381.P18178518989477121008.f1, SequenceMachineLib.rec_of_lt]
  have hf1 : A047381.P18178518989477121008.f1 1 = 6 := by
    simp [A047381.P18178518989477121008.f1, SequenceMachineLib.rec_of_lt]
  have hf_rec : ∀ k : ℕ, 2 ≤ k →
      A047381.P18178518989477121008.f1 k =
        7 + A047381.P18178518989477121008.f1 (k - 2) := by
    intro k hk
    have hlt : k - 2 < k := by omega
    have h := @SequenceMachineLib.rec_of_le ℕ _ [3, 6]
      (fun n f => 7 + f (n - 2)) k (by simpa using hk)
    simpa [A047381.P18178518989477121008.f1, hlt] using h
  have hf_formula : ∀ j : ℕ,
      A047381.P18178518989477121008.f1 j = 3 + 7 * (j / 2) + 3 * (j % 2) := by
    intro j
    refine Nat.strong_induction_on j ?_
    intro j ih
    by_cases hj : j < 2
    · have hjcases : j = 0 ∨ j = 1 := by omega
      rcases hjcases with rfl | rfl
      · simp [hf0]
      · simp [hf1]
    · rw [hf_rec j (by omega), ih (j - 2) (by omega)]
      omega
  have hp_iff : ∀ x : ℕ,
      (∀ j : ℕ, A047381.P18178518989477121008.f1 j ≠ x) ↔
        x % 7 ≠ 3 ∧ x % 7 ≠ 6 := by
    intro x
    constructor
    · intro hx
      constructor
      · intro hmod
        apply hx (2 * (x / 7))
        rw [hf_formula]
        omega
      · intro hmod
        apply hx (2 * (x / 7) + 1)
        rw [hf_formula]
        omega
    · intro hx j hj
      have hjmod : A047381.P18178518989477121008.f1 j % 7 = 3 ∨
          A047381.P18178518989477121008.f1 j % 7 = 6 := by
        rw [hf_formula]
        have h2 : j % 2 = 0 ∨ j % 2 = 1 := by omega
        rcases h2 with h2 | h2 <;> omega
      rw [hj] at hjmod
      rcases hjmod with hm | hm
      · exact hx.1 hm
      · exact hx.2 hm
  have hpFn : ∀ n : ℕ, ∀ j : ℕ,
      A047381.P18178518989477121008.f1 j ≠ (n + 2 * n / 5) := by
    intro n
    rw [hp_iff]
    refine ⟨by omega, by omega⟩
  have hgap : ∀ n : ℕ,
      ((n + 1) + 2 * (n + 1) / 5 = (n + 2 * n / 5) + 1) ∨
        (((n + 1) + 2 * (n + 1) / 5 = (n + 2 * n / 5) + 2) ∧
          (((n + 2 * n / 5) + 1) % 7 = 3 ∨ ((n + 2 * n / 5) + 1) % 7 = 6)) := by
    intro n
    have hr : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
    rcases hr with h | h | h | h | h <;> omega
  have hcount : ∀ n : ℕ,
      Nat.count (fun x : ℕ => ∀ j : ℕ,
        A047381.P18178518989477121008.f1 j ≠ x) (n + 2 * n / 5) = n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rcases hgap n with hg | hg
        · show Nat.count (fun x : ℕ => ∀ j : ℕ,
              A047381.P18178518989477121008.f1 j ≠ x)
              ((n + 1) + 2 * (n + 1) / 5) = n + 1
          rw [hg]
          simp [Nat.count_succ, ih, hpFn n]
        · obtain ⟨hg, hmidmod⟩ := hg
          show Nat.count (fun x : ℕ => ∀ j : ℕ,
              A047381.P18178518989477121008.f1 j ≠ x)
              ((n + 1) + 2 * (n + 1) / 5) = n + 1
          rw [hg]
          have hnotp : ¬ (∀ j : ℕ,
              A047381.P18178518989477121008.f1 j ≠ (n + 2 * n / 5) + 1) := by
            intro hp
            have hne := (hp_iff _).mp hp
            rcases hmidmod with hm | hm
            · exact hne.1 hm
            · exact hne.2 hm
          have e1 : Nat.count (fun x : ℕ => ∀ j : ℕ,
              A047381.P18178518989477121008.f1 j ≠ x)
              ((n + 2 * n / 5) + 1) = n + 1 := by
            simp [Nat.count_succ, ih, hpFn n]
          have e2 : (n + 2 * n / 5) + 2 = ((n + 2 * n / 5) + 1) + 1 := by omega
          rw [e2, Nat.count_succ, e1]
          simp [hnotp]
  have haF : ∀ n : ℕ, A047381.P18178518989477121008.a n = n + 2 * n / 5 := by
    intro n
    have h := @Nat.nth_count
      (fun x : ℕ => ∀ j : ℕ, A047381.P18178518989477121008.f1 j ≠ x)
      _ (n + 2 * n / 5) (hpFn n)
    rw [hcount n] at h
    simp only [A047381.P18178518989477121008.a,
      SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    exact h
  have hB_rec : ∀ k : ℕ, 6 ≤ k →
      A047381.P14519443007112795214.a k =
        A047381.P14519443007112795214.a (k - 1) +
          A047381.P14519443007112795214.a (k - 5) -
          A047381.P14519443007112795214.a (k - 6) := by
    intro k hk
    have h1 : k - 1 < k := by omega
    have h5 : k - 5 < k := by omega
    have h6 : k - 6 < k := by omega
    have h := @SequenceMachineLib.rec_of_le ℤ _ [0, 1, 2, 4, 5, 7]
      (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) k (by simpa using hk)
    simpa [A047381.P14519443007112795214.a, h1, h5, h6] using h
  have hB : ∀ n : ℕ, A047381.P14519443007112795214.a n =
      ((n + 2 * n / 5 : ℕ) : ℤ) := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n ih
    by_cases hn : n < 6
    · have hcases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;>
        norm_num [A047381.P14519443007112795214.a, SequenceMachineLib.rec_of_lt]
    · have hk : 6 ≤ n := by omega
      have hnat : ((n - 1) + 2 * (n - 1) / 5) + ((n - 5) + 2 * (n - 5) / 5) =
          (n + 2 * n / 5) + ((n - 6) + 2 * (n - 6) / 5) := by
        have hr : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
        rcases hr with h | h | h | h | h <;> omega
      rw [hB_rec n hk, ih (n - 1) (by omega), ih (n - 5) (by omega), ih (n - 6) (by omega)]
      have hnatZ : (((n - 1) + 2 * (n - 1) / 5 + ((n - 5) + 2 * (n - 5) / 5) : ℕ) : ℤ) =
          ((n + 2 * n / 5 + ((n - 6) + 2 * (n - 6) / 5) : ℕ) : ℤ) := by
        exact_mod_cast hnat
      push_cast at hnatZ
      omega
  rw [haF n]
  simpa [A047381] using (hB n).symm
