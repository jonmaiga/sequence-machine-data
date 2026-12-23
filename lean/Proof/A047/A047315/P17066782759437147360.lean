import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[A047357(n+1)]` -/
theorem A047315.P17066782759437147360.correct : A047315.P17066782759437147360.Spec := by
  intro n
  classical
  have hCstep : ∀ k, 4 ≤ k → A047357.P4875298562657142387.a k =
      A047357.P4875298562657142387.a (k - 1) +
        A047357.P4875298562657142387.a (k - 3) -
        A047357.P4875298562657142387.a (k - 4) := by
    intro k hk
    have h := SequenceMachineLib.rec_of_le ([0, 1, 3, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := k) hk
    simp only [A047357.P4875298562657142387.a]
    rw [h]
    simp [show k - 1 < k by omega, show k - 3 < k by omega, show k - 4 < k by omega]
  have hBstep : ∀ k, 5 ≤ k → A047315.P6240883607167264711.a k =
      A047315.P6240883607167264711.a (k - 1) +
        A047315.P6240883607167264711.a (k - 4) -
        A047315.P6240883607167264711.a (k - 5) := by
    intro k hk
    have h := SequenceMachineLib.rec_of_le ([2, 4, 5, 6, 9] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := k) hk
    simp only [A047315.P6240883607167264711.a]
    rw [h]
    simp [show k - 1 < k by omega, show k - 4 < k by omega, show k - 5 < k by omega]
  have hC : ∀ k, A047357.P4875298562657142387.a k =
      ((if k % 3 = 0 then 7 * (k / 3) else if k % 3 = 1 then 7 * (k / 3) + 1 else 7 * (k / 3) + 3 : ℕ) : ℤ) := by
    intro k
    induction k using Nat.strong_induction_on
    rename_i k ih
    by_cases hk : k < 4
    · interval_cases k <;> norm_num [A047357.P4875298562657142387.a, SequenceMachineLib.rec_of_lt]
    · have hk4 : 4 ≤ k := by omega
      rw [hCstep k hk4, ih (k - 1) (by omega), ih (k - 3) (by omega), ih (k - 4) (by omega)]
      have hm : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
      rcases hm with hm | hm | hm
      · have h1 : (k - 1) % 3 = 2 := by omega
        have h2 : (k - 3) % 3 = 0 := by omega
        have h3 : (k - 4) % 3 = 2 := by omega
        simp [hm, h1, h2, h3] <;> omega
      · have h1 : (k - 1) % 3 = 0 := by omega
        have h2 : (k - 3) % 3 = 1 := by omega
        have h3 : (k - 4) % 3 = 0 := by omega
        simp [hm, h1, h2, h3] <;> omega
      · have h1 : (k - 1) % 3 = 1 := by omega
        have h2 : (k - 3) % 3 = 2 := by omega
        have h3 : (k - 4) % 3 = 1 := by omega
        simp [hm, h1, h2, h3] <;> omega
  have hB : ∀ k, A047315.P6240883607167264711.a k =
      ((if k % 4 = 0 then 7 * (k / 4) + 2 else if k % 4 = 1 then 7 * (k / 4) + 4 else if k % 4 = 2 then 7 * (k / 4) + 5 else 7 * (k / 4) + 6 : ℕ) : ℤ) := by
    intro k
    induction k using Nat.strong_induction_on
    rename_i k ih
    by_cases hk : k < 5
    · interval_cases k <;> norm_num [A047315.P6240883607167264711.a, SequenceMachineLib.rec_of_lt]
    · have hk5 : 5 ≤ k := by omega
      rw [hBstep k hk5, ih (k - 1) (by omega), ih (k - 4) (by omega), ih (k - 5) (by omega)]
      have hm : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
      rcases hm with hm | hm | hm | hm
      · have h1 : (k - 1) % 4 = 3 := by omega
        have h2 : (k - 4) % 4 = 0 := by omega
        have h3 : (k - 5) % 4 = 3 := by omega
        simp [hm, h1, h2, h3] <;> omega
      · have h1 : (k - 1) % 4 = 0 := by omega
        have h2 : (k - 4) % 4 = 1 := by omega
        have h3 : (k - 5) % 4 = 0 := by omega
        simp [hm, h1, h2, h3] <;> omega
      · have h1 : (k - 1) % 4 = 1 := by omega
        have h2 : (k - 4) % 4 = 2 := by omega
        have h3 : (k - 5) % 4 = 1 := by omega
        simp [hm, h1, h2, h3] <;> omega
      · have h1 : (k - 1) % 4 = 2 := by omega
        have h2 : (k - 4) % 4 = 3 := by omega
        have h3 : (k - 5) % 4 = 2 := by omega
        simp [hm, h1, h2, h3] <;> omega
  have hf : ∀ j, A047315.P17066782759437147360.f1 j =
      ((if j % 3 = 0 then 7 * (j / 3) else if j % 3 = 1 then 7 * (j / 3) + 1 else 7 * (j / 3) + 3 : ℕ) : ℤ) := by
    intro j
    simp only [A047315.P17066782759437147360.f1, SequenceMachineLib.memo_apply, A047357, Nat.add_sub_cancel]
    exact hC j
  have hp : ∀ x : ℕ, (∀ j, A047315.P17066782759437147360.f1 j ≠ (x : ℤ)) ↔
      x % 7 = 2 ∨ x % 7 = 4 ∨ x % 7 = 5 ∨ x % 7 = 6 := by
    intro x
    constructor
    · intro hx
      have hm : x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4 ∨ x % 7 = 5 ∨ x % 7 = 6 := by omega
      rcases hm with hm | hm | hm | hm | hm | hm | hm
      · exfalso
        apply hx (3 * (x / 7))
        rw [hf]
        have h1 : (3 * (x / 7)) % 3 = 0 := by omega
        have h2 : (3 * (x / 7)) / 3 = x / 7 := by omega
        simp [h1, h2] <;> omega
      · exfalso
        apply hx (3 * (x / 7) + 1)
        rw [hf]
        have h1 : (3 * (x / 7) + 1) % 3 = 1 := by omega
        have h2 : (3 * (x / 7) + 1) / 3 = x / 7 := by omega
        simp [h1, h2] <;> omega
      · exact Or.inl hm
      · exfalso
        apply hx (3 * (x / 7) + 2)
        rw [hf]
        have h1 : (3 * (x / 7) + 2) % 3 = 2 := by omega
        have h2 : (3 * (x / 7) + 2) / 3 = x / 7 := by omega
        simp [h1, h2] <;> omega
      · exact Or.inr (Or.inl hm)
      · exact Or.inr (Or.inr (Or.inl hm))
      · exact Or.inr (Or.inr (Or.inr hm))
    · intro hx j hj
      rw [hf j] at hj
      have hjx : (if j % 3 = 0 then 7 * (j / 3) else if j % 3 = 1 then 7 * (j / 3) + 1 else 7 * (j / 3) + 3 : ℕ) = x := by
        exact_mod_cast hj
      have hm : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
      rcases hm with hm | hm | hm
      · have hmod : x % 7 = 0 := by
          rw [← hjx]
          simp [hm] <;> omega
        rcases hx with h | h | h | h <;> omega
      · have hmod : x % 7 = 1 := by
          rw [← hjx]
          simp [hm] <;> omega
        rcases hx with h | h | h | h <;> omega
      · have hmod : x % 7 = 3 := by
          rw [← hjx]
          simp [hm] <;> omega
        rcases hx with h | h | h | h <;> omega
  have hcount : ∀ m, Nat.count (fun x => ∀ j, A047315.P17066782759437147360.f1 j ≠ (x : ℤ)) m =
      4 * (m / 7) + (if m % 7 ≤ 2 then 0 else if m % 7 = 3 then 1 else if m % 7 = 4 then 1 else if m % 7 = 5 then 2 else if m % 7 = 6 then 3 else 4) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      have hm : m % 7 = 0 ∨ m % 7 = 1 ∨ m % 7 = 2 ∨ m % 7 = 3 ∨ m % 7 = 4 ∨ m % 7 = 5 ∨ m % 7 = 6 := by omega
      rcases hm with hm | hm | hm | hm | hm | hm | hm
      · have hpm : ¬ ∀ j, A047315.P17066782759437147360.f1 j ≠ (m : ℤ) := by
          intro h
          have h2 := (hp m).mp h
          rcases h2 with h2 | h2 | h2 | h2 <;> omega
        rw [if_neg hpm]
        have hm1 : (m + 1) % 7 = 1 := by omega
        have hd : (m + 1) / 7 = m / 7 := by omega
        simp [hm, hm1, hd] <;> omega
      · have hpm : ¬ ∀ j, A047315.P17066782759437147360.f1 j ≠ (m : ℤ) := by
          intro h
          have h2 := (hp m).mp h
          rcases h2 with h2 | h2 | h2 | h2 <;> omega
        rw [if_neg hpm]
        have hm1 : (m + 1) % 7 = 2 := by omega
        have hd : (m + 1) / 7 = m / 7 := by omega
        simp [hm, hm1, hd] <;> omega
      · have hpm : ∀ j, A047315.P17066782759437147360.f1 j ≠ (m : ℤ) :=
          (hp m).mpr (Or.inl hm)
        rw [if_pos hpm]
        have hm1 : (m + 1) % 7 = 3 := by omega
        have hd : (m + 1) / 7 = m / 7 := by omega
        simp [hm, hm1, hd] <;> omega
      · have hpm : ¬ ∀ j, A047315.P17066782759437147360.f1 j ≠ (m : ℤ) := by
          intro h
          have h2 := (hp m).mp h
          rcases h2 with h2 | h2 | h2 | h2 <;> omega
        rw [if_neg hpm]
        have hm1 : (m + 1) % 7 = 4 := by omega
        have hd : (m + 1) / 7 = m / 7 := by omega
        simp [hm, hm1, hd] <;> omega
      · have hpm : ∀ j, A047315.P17066782759437147360.f1 j ≠ (m : ℤ) :=
          (hp m).mpr (Or.inr (Or.inl hm))
        rw [if_pos hpm]
        have hm1 : (m + 1) % 7 = 5 := by omega
        have hd : (m + 1) / 7 = m / 7 := by omega
        simp [hm, hm1, hd] <;> omega
      · have hpm : ∀ j, A047315.P17066782759437147360.f1 j ≠ (m : ℤ) :=
          (hp m).mpr (Or.inr (Or.inr (Or.inl hm)))
        rw [if_pos hpm]
        have hm1 : (m + 1) % 7 = 6 := by omega
        have hd : (m + 1) / 7 = m / 7 := by omega
        simp [hm, hm1, hd] <;> omega
      · have hpm : ∀ j, A047315.P17066782759437147360.f1 j ≠ (m : ℤ) :=
          (hp m).mpr (Or.inr (Or.inr (Or.inr hm)))
        rw [if_pos hpm]
        have hm1 : (m + 1) % 7 = 0 := by omega
        have hd : (m + 1) / 7 = m / 7 + 1 := by omega
        simp [hm, hm1, hd] <;> omega
  have hmodn : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  have hpB : ∀ j, A047315.P17066782759437147360.f1 j ≠
      (((if n % 4 = 0 then 7 * (n / 4) + 2 else if n % 4 = 1 then 7 * (n / 4) + 4 else if n % 4 = 2 then 7 * (n / 4) + 5 else 7 * (n / 4) + 6 : ℕ)) : ℤ) := by
    apply (hp _).mpr
    rcases hmodn with hm | hm | hm | hm
    · have hEb : (if n % 4 = 0 then 7 * (n / 4) + 2 else if n % 4 = 1 then 7 * (n / 4) + 4 else if n % 4 = 2 then 7 * (n / 4) + 5 else 7 * (n / 4) + 6 : ℕ) = 7 * (n / 4) + 2 := by simp [hm]
      have hmod : (if n % 4 = 0 then 7 * (n / 4) + 2 else if n % 4 = 1 then 7 * (n / 4) + 4 else if n % 4 = 2 then 7 * (n / 4) + 5 else 7 * (n / 4) + 6 : ℕ) % 7 = 2 := by
        rw [hEb]; omega
      exact Or.inl hmod
    · have hEb : (if n % 4 = 0 then 7 * (n / 4) + 2 else if n % 4 = 1 then 7 * (n / 4) + 4 else if n % 4 = 2 then 7 * (n / 4) + 5 else 7 * (n / 4) + 6 : ℕ) = 7 * (n / 4) + 4 := by simp [hm]
      have hmod : (if n % 4 = 0 then 7 * (n / 4) + 2 else if n % 4 = 1 then 7 * (n / 4) + 4 else if n % 4 = 2 then 7 * (n / 4) + 5 else 7 * (n / 4) + 6 : ℕ) % 7 = 4 := by
        rw [hEb]; omega
      exact Or.inr (Or.inl hmod)
    · have hEb : (if n % 4 = 0 then 7 * (n / 4) + 2 else if n % 4 = 1 then 7 * (n / 4) + 4 else if n % 4 = 2 then 7 * (n / 4) + 5 else 7 * (n / 4) + 6 : ℕ) = 7 * (n / 4) + 5 := by simp [hm]
      have hmod : (if n % 4 = 0 then 7 * (n / 4) + 2 else if n % 4 = 1 then 7 * (n / 4) + 4 else if n % 4 = 2 then 7 * (n / 4) + 5 else 7 * (n / 4) + 6 : ℕ) % 7 = 5 := by
        rw [hEb]; omega
      exact Or.inr (Or.inr (Or.inl hmod))
    · have hEb : (if n % 4 = 0 then 7 * (n / 4) + 2 else if n % 4 = 1 then 7 * (n / 4) + 4 else if n % 4 = 2 then 7 * (n / 4) + 5 else 7 * (n / 4) + 6 : ℕ) = 7 * (n / 4) + 6 := by simp [hm]
      have hmod : (if n % 4 = 0 then 7 * (n / 4) + 2 else if n % 4 = 1 then 7 * (n / 4) + 4 else if n % 4 = 2 then 7 * (n / 4) + 5 else 7 * (n / 4) + 6 : ℕ) % 7 = 6 := by
        rw [hEb]; omega
      exact Or.inr (Or.inr (Or.inr hmod))
  have hcountB : Nat.count (fun x => ∀ j, A047315.P17066782759437147360.f1 j ≠ (x : ℤ))
      (if n % 4 = 0 then 7 * (n / 4) + 2 else if n % 4 = 1 then 7 * (n / 4) + 4 else if n % 4 = 2 then 7 * (n / 4) + 5 else 7 * (n / 4) + 6 : ℕ) = n := by
    rw [hcount]
    rcases hmodn with hm | hm | hm | hm
    · have hEb : (if n % 4 = 0 then 7 * (n / 4) + 2 else if n % 4 = 1 then 7 * (n / 4) + 4 else if n % 4 = 2 then 7 * (n / 4) + 5 else 7 * (n / 4) + 6 : ℕ) = 7 * (n / 4) + 2 := by simp [hm]
      have hmod : (if n % 4 = 0 then 7 * (n / 4) + 2 else if n % 4 = 1 then 7 * (n / 4) + 4 else if n % 4 = 2 then 7 * (n / 4) + 5 else 7 * (n / 4) + 6 : ℕ) % 7 = 2 := by
        rw [hEb]; omega
      have hdiv : (if n % 4 = 0 then 7 * (n / 4) + 2 else if n % 4 = 1 then 7 * (n / 4) + 4 else if n % 4 = 2 then 7 * (n / 4) + 5 else 7 * (n / 4) + 6 : ℕ) / 7 = n / 4 := by
        rw [hEb]; omega
      simp [hmod, hdiv] <;> omega
    · have hEb : (if n % 4 = 0 then 7 * (n / 4) + 2 else if n % 4 = 1 then 7 * (n / 4) + 4 else if n % 4 = 2 then 7 * (n / 4) + 5 else 7 * (n / 4) + 6 : ℕ) = 7 * (n / 4) + 4 := by simp [hm]
      have hmod : (if n % 4 = 0 then 7 * (n / 4) + 2 else if n % 4 = 1 then 7 * (n / 4) + 4 else if n % 4 = 2 then 7 * (n / 4) + 5 else 7 * (n / 4) + 6 : ℕ) % 7 = 4 := by
        rw [hEb]; omega
      have hdiv : (if n % 4 = 0 then 7 * (n / 4) + 2 else if n % 4 = 1 then 7 * (n / 4) + 4 else if n % 4 = 2 then 7 * (n / 4) + 5 else 7 * (n / 4) + 6 : ℕ) / 7 = n / 4 := by
        rw [hEb]; omega
      simp [hmod, hdiv] <;> omega
    · have hEb : (if n % 4 = 0 then 7 * (n / 4) + 2 else if n % 4 = 1 then 7 * (n / 4) + 4 else if n % 4 = 2 then 7 * (n / 4) + 5 else 7 * (n / 4) + 6 : ℕ) = 7 * (n / 4) + 5 := by simp [hm]
      have hmod : (if n % 4 = 0 then 7 * (n / 4) + 2 else if n % 4 = 1 then 7 * (n / 4) + 4 else if n % 4 = 2 then 7 * (n / 4) + 5 else 7 * (n / 4) + 6 : ℕ) % 7 = 5 := by
        rw [hEb]; omega
      have hdiv : (if n % 4 = 0 then 7 * (n / 4) + 2 else if n % 4 = 1 then 7 * (n / 4) + 4 else if n % 4 = 2 then 7 * (n / 4) + 5 else 7 * (n / 4) + 6 : ℕ) / 7 = n / 4 := by
        rw [hEb]; omega
      simp [hmod, hdiv] <;> omega
    · have hEb : (if n % 4 = 0 then 7 * (n / 4) + 2 else if n % 4 = 1 then 7 * (n / 4) + 4 else if n % 4 = 2 then 7 * (n / 4) + 5 else 7 * (n / 4) + 6 : ℕ) = 7 * (n / 4) + 6 := by simp [hm]
      have hmod : (if n % 4 = 0 then 7 * (n / 4) + 2 else if n % 4 = 1 then 7 * (n / 4) + 4 else if n % 4 = 2 then 7 * (n / 4) + 5 else 7 * (n / 4) + 6 : ℕ) % 7 = 6 := by
        rw [hEb]; omega
      have hdiv : (if n % 4 = 0 then 7 * (n / 4) + 2 else if n % 4 = 1 then 7 * (n / 4) + 4 else if n % 4 = 2 then 7 * (n / 4) + 5 else 7 * (n / 4) + 6 : ℕ) / 7 = n / 4 := by
        rw [hEb]; omega
      simp [hmod, hdiv] <;> omega
  have hnth : Nat.nth (fun x => ∀ j, A047315.P17066782759437147360.f1 j ≠ (x : ℤ)) n =
      (if n % 4 = 0 then 7 * (n / 4) + 2 else if n % 4 = 1 then 7 * (n / 4) + 4 else if n % 4 = 2 then 7 * (n / 4) + 5 else 7 * (n / 4) + 6 : ℕ) := by
    have h := Nat.nth_count (p := fun x => ∀ j, A047315.P17066782759437147360.f1 j ≠ (x : ℤ)) hpB
    rw [hcountB] at h
    exact h
  simp only [A047315.P17066782759437147360.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
  rw [hnth]
  simp only [A047315, Nat.add_sub_cancel]
  exact (hB n).symm
