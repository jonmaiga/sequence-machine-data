import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[n*(n+1)%3-3]` -/
theorem A047236.P16822465463704207900.correct : A047236.P16822465463704207900.Spec := by
  classical
  intro n
  have hf : ∀ j, P16822465463704207900.f1 j = ((j * ((j + 1) % 3) : ℕ) : ℤ) - 3 := by
    intro j
    simp [P16822465463704207900.f1]
  have eval0 : ∀ j : ℕ, j % 3 = 0 → P16822465463704207900.f1 j = (j : ℤ) - 3 := by
    intro j hj
    rw [hf j]
    have h1 : (j + 1) % 3 = 1 := by omega
    rw [h1]
    simp
  have eval1 : ∀ j : ℕ, j % 3 = 1 → P16822465463704207900.f1 j = 2 * (j : ℤ) - 3 := by
    intro j hj
    rw [hf j]
    have h1 : (j + 1) % 3 = 2 := by omega
    rw [h1]
    push_cast
    ring
  have eval2 : ∀ j : ℕ, j % 3 = 2 → P16822465463704207900.f1 j = -3 := by
    intro j hj
    rw [hf j]
    have h1 : (j + 1) % 3 = 0 := by omega
    rw [h1]
    simp
  have hiff : ∀ x : ℕ, (∀ j, P16822465463704207900.f1 j ≠ (x : ℤ)) ↔
      x % 6 = 1 ∨ x % 6 = 2 ∨ x % 6 = 4 := by
    intro x
    have hx6 : x % 6 = 0 ∨ x % 6 = 1 ∨ x % 6 = 2 ∨ x % 6 = 3 ∨ x % 6 = 4 ∨ x % 6 = 5 := by omega
    rcases hx6 with hx | hx | hx | hx | hx | hx
    · constructor
      · intro hall
        exfalso
        apply hall (x + 3)
        rw [eval0 _ (by omega)]
        push_cast
        ring
      · intro h
        exfalso
        omega
    · constructor
      · intro _
        exact Or.inl hx
      · intro _ j hj
        rcases (show j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 by omega) with hj3 | hj3 | hj3
        · rw [eval0 j hj3] at hj; omega
        · rw [eval1 j hj3] at hj; omega
        · rw [eval2 j hj3] at hj; omega
    · constructor
      · intro _
        exact Or.inr (Or.inl hx)
      · intro _ j hj
        rcases (show j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 by omega) with hj3 | hj3 | hj3
        · rw [eval0 j hj3] at hj; omega
        · rw [eval1 j hj3] at hj; omega
        · rw [eval2 j hj3] at hj; omega
    · constructor
      · intro hall
        exfalso
        apply hall (x + 3)
        rw [eval0 _ (by omega)]
        push_cast
        ring
      · intro h
        exfalso
        omega
    · constructor
      · intro _
        exact Or.inr (Or.inr hx)
      · intro _ j hj
        rcases (show j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 by omega) with hj3 | hj3 | hj3
        · rw [eval0 j hj3] at hj; omega
        · rw [eval1 j hj3] at hj; omega
        · rw [eval2 j hj3] at hj; omega
    · constructor
      · intro hall
        exfalso
        apply hall (3 * (x / 6) + 4)
        rw [eval1 _ (by omega)]
        push_cast
        omega
      · intro h
        exfalso
        omega
  have hcount : ∀ m : ℕ, Nat.count (fun x : ℕ => ∀ j, P16822465463704207900.f1 j ≠ (x : ℤ)) m =
      m - ((m + 5) / 6 + (m + 2) / 6 + m / 6) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      by_cases hp : ∀ j, P16822465463704207900.f1 j ≠ (m : ℤ)
      · rw [if_pos hp]
        have hmod := (hiff m).mp hp
        omega
      · rw [if_neg hp]
        have hmod : ¬ (m % 6 = 1 ∨ m % 6 = 2 ∨ m % 6 = 4) :=
          fun h => hp ((hiff m).mpr h)
        omega
  have hpG : ∀ j, P16822465463704207900.f1 j ≠
      (((2 * n + 1 - (if n % 3 = 0 then 0 else 1) : ℕ)) : ℤ) := by
    apply (hiff _).mpr
    by_cases hn : n % 3 = 0
    · apply Or.inl
      have hg : 2 * n + 1 - (if n % 3 = 0 then 0 else 1) = 2 * n + 1 := by
        rw [if_pos hn]; omega
      rw [hg]; omega
    · have hg : 2 * n + 1 - (if n % 3 = 0 then 0 else 1) = 2 * n := by
        rw [if_neg hn]; omega
      have hn12 : n % 3 = 1 ∨ n % 3 = 2 := by omega
      rcases hn12 with h | h
      · apply Or.inr; apply Or.inl; rw [hg]; omega
      · apply Or.inr; apply Or.inr; rw [hg]; omega
  have hcountG : Nat.count (fun x : ℕ => ∀ j, P16822465463704207900.f1 j ≠ (x : ℤ))
      (2 * n + 1 - (if n % 3 = 0 then 0 else 1)) = n := by
    rw [hcount]
    by_cases hn : n % 3 = 0
    · have hg : 2 * n + 1 - (if n % 3 = 0 then 0 else 1) = 2 * n + 1 := by
        rw [if_pos hn]; omega
      rw [hg]; omega
    · have hg : 2 * n + 1 - (if n % 3 = 0 then 0 else 1) = 2 * n := by
        rw [if_neg hn]; omega
      rw [hg]; omega
  have hnth : Nat.nth (fun x : ℕ => ∀ j, P16822465463704207900.f1 j ≠ (x : ℤ)) n =
      2 * n + 1 - (if n % 3 = 0 then 0 else 1) := by
    have h := Nat.nth_count (p := fun x : ℕ => ∀ j, P16822465463704207900.f1 j ≠ (x : ℤ)) hpG
    rw [hcountG] at h
    exact h
  have ha : P16822465463704207900.a n = 2 * n + 1 - (if n % 3 = 0 then 0 else 1) := by
    simp only [P16822465463704207900.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    exact hnth
  have hb : ∀ k : ℕ, P292911758985986532.a k =
      2 * (k : ℤ) + 1 - (if k % 3 = 0 then (0 : ℤ) else 1) := by
    intro k
    induction k using Nat.strong_induction_on
    rename_i k ih
    by_cases hk : k < 4
    · have hv0 : P292911758985986532.a 0 = 1 := by
        have h := SequenceMachineLib.rec_of_lt ([1, 2, 4, 7] : List ℤ)
          (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
          (show (0 : ℕ) < ([1, 2, 4, 7] : List ℤ).length by norm_num)
        simpa [P292911758985986532.a] using h
      have hv1 : P292911758985986532.a 1 = 2 := by
        have h := SequenceMachineLib.rec_of_lt ([1, 2, 4, 7] : List ℤ)
          (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
          (show (1 : ℕ) < ([1, 2, 4, 7] : List ℤ).length by norm_num)
        simpa [P292911758985986532.a] using h
      have hv2 : P292911758985986532.a 2 = 4 := by
        have h := SequenceMachineLib.rec_of_lt ([1, 2, 4, 7] : List ℤ)
          (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
          (show (2 : ℕ) < ([1, 2, 4, 7] : List ℤ).length by norm_num)
        simpa [P292911758985986532.a] using h
      have hv3 : P292911758985986532.a 3 = 7 := by
        have h := SequenceMachineLib.rec_of_lt ([1, 2, 4, 7] : List ℤ)
          (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
          (show (3 : ℕ) < ([1, 2, 4, 7] : List ℤ).length by norm_num)
        simpa [P292911758985986532.a] using h
      have hk4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases hk4 with rfl | rfl | rfl | rfl
      · rw [hv0]; norm_num
      · rw [hv1]; norm_num
      · rw [hv2]; norm_num
      · rw [hv3]; norm_num
    · have hk4le : 4 ≤ k := by omega
      have hrec : P292911758985986532.a k =
          P292911758985986532.a (k - 1) + P292911758985986532.a (k - 3) -
            P292911758985986532.a (k - 4) := by
        have hlen : ([1, 2, 4, 7] : List ℤ).length ≤ k := by
          show 4 ≤ k; omega
        have h := SequenceMachineLib.rec_of_le ([1, 2, 4, 7] : List ℤ)
          (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) hlen
        have e1 : k - 1 < k := by omega
        have e3 : k - 3 < k := by omega
        have e4 : k - 4 < k := by omega
        simpa [P292911758985986532.a, e1, e3, e4] using h
      rw [hrec, ih (k - 1) (by omega), ih (k - 3) (by omega), ih (k - 4) (by omega)]
      split_ifs <;> omega
  have hB : A047236 (n + 1) = 2 * (n : ℤ) + 1 - (if n % 3 = 0 then (0 : ℤ) else 1) := by
    have hnB := hb n
    simp only [A047236, Nat.add_sub_cancel]
    exact hnB
  by_cases hn : n % 3 = 0
  · have hg : 2 * n + 1 - (if n % 3 = 0 then 0 else 1) = 2 * n + 1 := by
      rw [if_pos hn]; omega
    rw [ha, hg, hB, if_pos hn]
    push_cast
    ring
  · have hg : 2 * n + 1 - (if n % 3 = 0 then 0 else 1) = 2 * n := by
      rw [if_neg hn]; omega
    rw [ha, hg, hB, if_neg hn]
    push_cast
    ring
