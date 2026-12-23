import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[n*and(2, n)!-1]` -/
theorem A047396.P4477418317242413403.correct : A047396.P4477418317242413403.Spec := by
  classical
  have hf1 : ∀ j : ℕ, P4477418317242413403.f1 j = (j * Nat.factorial (Nat.land 2 j) : ℤ) - 1 := by
    intro j
    simp only [P4477418317242413403.f1, SequenceMachineLib.memo_apply]
  have hland : ∀ y : ℕ, Nat.land 2 y = if 2 ≤ y % 4 then 2 else 0 := by
    intro y
    apply Nat.eq_of_testBit_eq
    intro i
    have h0i : Nat.testBit 0 i = false := by simp [Nat.testBit]
    by_cases hi : i = 1
    · subst hi
      have h21 : Nat.testBit 2 1 = true := by decide
      have hs : y >>> 1 = y / 2 := by
        rw [Nat.shiftRight_eq_div_pow]
      by_cases hy : 2 ≤ y % 4
      · rw [if_pos hy]
        have hmod : y / 2 % 2 = 1 := by omega
        have hby : Nat.testBit y 1 = true := by
          simp [Nat.testBit, Nat.bodd, hs, hmod]
        simp [Nat.testBit_land, h21, hby]
      · rw [if_neg hy]
        have hmod : y / 2 % 2 = 0 := by omega
        have hby : Nat.testBit y 1 = false := by
          simp [Nat.testBit, Nat.bodd, hs, hmod]
        have h01 : Nat.testBit 0 1 = false := by decide
        simp [Nat.testBit_land, h21, hby, h01]
    · have h2i : Nat.testBit 2 i = false := by
        by_cases hlt : i < 1
        · interval_cases i <;> decide
        · have hi2 : 2 ≤ i := by omega
          obtain ⟨k, rfl⟩ : ∃ k, i = 2 + k := ⟨i - 2, by omega⟩
          have hs : (2 : ℕ) >>> (2 + k) = 0 := by
            rw [Nat.shiftRight_add, show (2 : ℕ) >>> 2 = 0 from rfl]
            simp
          simp [Nat.testBit, hs]
      by_cases hy : 2 ≤ y % 4
      · rw [if_pos hy]
        simp [Nat.testBit_land, h2i]
      · rw [if_neg hy]
        simp [Nat.testBit_land, h2i, h0i]
  have hp_iff : ∀ x : ℕ, (∀ j, P4477418317242413403.f1 j ≠ (x : ℤ)) ↔ x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 6 := by
    intro x
    constructor
    · intro hP
      by_contra hcon
      push_neg at hcon
      have hcomp : x % 8 = 0 ∨ x % 8 = 3 ∨ x % 8 = 4 ∨ x % 8 = 5 ∨ x % 8 = 7 := by omega
      rcases hcomp with h | h | h | h | h
      · exact hP (x + 1) (by
          have h1 : ¬ 2 ≤ (x + 1) % 4 := by omega
          have hf0 : Nat.factorial 0 = 1 := rfl
          rw [hf1 (x + 1), hland (x + 1), if_neg h1, hf0]
          push_cast
          ring)
      · exact hP (x + 1) (by
          have h1 : ¬ 2 ≤ (x + 1) % 4 := by omega
          have hf0 : Nat.factorial 0 = 1 := rfl
          rw [hf1 (x + 1), hland (x + 1), if_neg h1, hf0]
          push_cast
          ring)
      · exact hP (x + 1) (by
          have h1 : ¬ 2 ≤ (x + 1) % 4 := by omega
          have hf0 : Nat.factorial 0 = 1 := rfl
          rw [hf1 (x + 1), hland (x + 1), if_neg h1, hf0]
          push_cast
          ring)
      · exact hP ((x + 1) / 2) (by
          have hge : 2 ≤ ((x + 1) / 2) % 4 := by omega
          have hmul : ((x + 1) / 2) * 2 = x + 1 := by omega
          have hmulZ : (((x + 1) / 2 : ℕ) : ℤ) * 2 = (x : ℤ) + 1 := by
            exact_mod_cast hmul
          have hf2 : Nat.factorial 2 = 2 := rfl
          rw [hf1 ((x + 1) / 2), hland ((x + 1) / 2), if_pos hge, hf2]
          push_cast
          omega)
      · exact hP (x + 1) (by
          have h1 : ¬ 2 ≤ (x + 1) % 4 := by omega
          have hf0 : Nat.factorial 0 = 1 := rfl
          rw [hf1 (x + 1), hland (x + 1), if_neg h1, hf0]
          push_cast
          ring)
    · intro hres j hj
      rw [hf1 j, hland j] at hj
      by_cases hc : 2 ≤ j % 4
      · rw [if_pos hc] at hj
        have hf2 : Nat.factorial 2 = 2 := rfl
        rw [hf2] at hj
        push_cast at hj
        rcases hres with hr | hr | hr <;> omega
      · rw [if_neg hc] at hj
        have hf0 : Nat.factorial 0 = 1 := rfl
        rw [hf0] at hj
        push_cast at hj
        rcases hres with hr | hr | hr <;> omega
  have hcount : ∀ m : ℕ, Nat.count (fun x => ∀ j, P4477418317242413403.f1 j ≠ (x : ℤ)) m = 3 * (m / 8) + (if m % 8 ≤ 1 then 0 else if m % 8 = 2 then 1 else if m % 8 = 7 then 3 else 2) := by
    intro m
    induction m with
    | zero => simp
    | succ m IH =>
      rw [Nat.count_succ, IH]
      by_cases hm : ∀ j, P4477418317242413403.f1 j ≠ (m : ℤ)
      · rw [if_pos hm]
        have hr := (hp_iff m).mp hm
        rcases hr with hr | hr | hr
        · have h1 : (m + 1) / 8 = m / 8 := by omega
          have h2 : (m + 1) % 8 = 2 := by omega
          rw [h1, h2, hr]
          split_ifs <;> omega
        · have h1 : (m + 1) / 8 = m / 8 := by omega
          have h2 : (m + 1) % 8 = 3 := by omega
          rw [h1, h2, hr]
          split_ifs <;> omega
        · have h1 : (m + 1) / 8 = m / 8 := by omega
          have h2 : (m + 1) % 8 = 7 := by omega
          rw [h1, h2, hr]
          split_ifs <;> omega
      · rw [if_neg hm]
        have hnr : ¬ (m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 6) := fun hr => hm ((hp_iff m).mpr hr)
        have hcomp : m % 8 = 0 ∨ m % 8 = 3 ∨ m % 8 = 4 ∨ m % 8 = 5 ∨ m % 8 = 7 := by omega
        rcases hcomp with hr | hr | hr | hr | hr
        · have h1 : (m + 1) / 8 = m / 8 := by omega
          have h2 : (m + 1) % 8 = 1 := by omega
          rw [h1, h2, hr]
          split_ifs <;> omega
        · have h1 : (m + 1) / 8 = m / 8 := by omega
          have h2 : (m + 1) % 8 = 4 := by omega
          rw [h1, h2, hr]
          split_ifs <;> omega
        · have h1 : (m + 1) / 8 = m / 8 := by omega
          have h2 : (m + 1) % 8 = 5 := by omega
          rw [h1, h2, hr]
          split_ifs <;> omega
        · have h1 : (m + 1) / 8 = m / 8 := by omega
          have h2 : (m + 1) % 8 = 6 := by omega
          rw [h1, h2, hr]
          split_ifs <;> omega
        · have h1 : (m + 1) / 8 = m / 8 + 1 := by omega
          have h2 : (m + 1) % 8 = 0 := by omega
          rw [h1, h2, hr]
          split_ifs <;> omega
  have hnth : ∀ n : ℕ, Nat.nth (fun x => ∀ j, P4477418317242413403.f1 j ≠ (x : ℤ)) n = 8 * (n / 3) + (if n % 3 = 0 then 1 else if n % 3 = 1 then 2 else 6) := by
    intro n
    by_cases h0 : n % 3 = 0
    · have hpC : ∀ j, P4477418317242413403.f1 j ≠ ((8 * (n / 3) + 1 : ℕ) : ℤ) := by
        apply (hp_iff _).mpr
        omega
      have hcountC : Nat.count (fun x => ∀ j, P4477418317242413403.f1 j ≠ (x : ℤ)) (8 * (n / 3) + 1) = n := by
        rw [hcount]
        have e1 : (8 * (n / 3) + 1) / 8 = n / 3 := by omega
        have e2 : (8 * (n / 3) + 1) % 8 = 1 := by omega
        rw [e1, e2]
        split_ifs <;> omega
      have h := Nat.nth_count (p := fun x => ∀ j, P4477418317242413403.f1 j ≠ (x : ℤ)) hpC
      rw [hcountC] at h
      rw [if_pos h0]
      exact h
    · by_cases h1 : n % 3 = 1
      · have hpC : ∀ j, P4477418317242413403.f1 j ≠ ((8 * (n / 3) + 2 : ℕ) : ℤ) := by
          apply (hp_iff _).mpr
          omega
        have hcountC : Nat.count (fun x => ∀ j, P4477418317242413403.f1 j ≠ (x : ℤ)) (8 * (n / 3) + 2) = n := by
          rw [hcount]
          have e1 : (8 * (n / 3) + 2) / 8 = n / 3 := by omega
          have e2 : (8 * (n / 3) + 2) % 8 = 2 := by omega
          rw [e1, e2]
          split_ifs <;> omega
        have h := Nat.nth_count (p := fun x => ∀ j, P4477418317242413403.f1 j ≠ (x : ℤ)) hpC
        rw [hcountC] at h
        rw [if_neg h0, if_pos h1]
        exact h
      · have h2 : n % 3 = 2 := by omega
        have hpC : ∀ j, P4477418317242413403.f1 j ≠ ((8 * (n / 3) + 6 : ℕ) : ℤ) := by
          apply (hp_iff _).mpr
          omega
        have hcountC : Nat.count (fun x => ∀ j, P4477418317242413403.f1 j ≠ (x : ℤ)) (8 * (n / 3) + 6) = n := by
          rw [hcount]
          have e1 : (8 * (n / 3) + 6) / 8 = n / 3 := by omega
          have e2 : (8 * (n / 3) + 6) % 8 = 6 := by omega
          rw [e1, e2]
          split_ifs <;> omega
        have h := Nat.nth_count (p := fun x => ∀ j, P4477418317242413403.f1 j ≠ (x : ℤ)) hpC
        rw [hcountC] at h
        rw [if_neg h0, if_neg h1]
        exact h
  have ha_eq : ∀ k : ℕ, P4477418317242413403.a k = Nat.nth (fun x => ∀ j, P4477418317242413403.f1 j ≠ (x : ℤ)) k := by
    intro k
    simp only [P4477418317242413403.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
  have hrec : ∀ k : ℕ, 4 ≤ k → A047396.P3219746775049119401.a k = A047396.P3219746775049119401.a (k - 1) + A047396.P3219746775049119401.a (k - 3) - A047396.P3219746775049119401.a (k - 4) := by
    intro k hk
    have hlen : ([1, 2, 6, 9] : List ℤ).length ≤ k := by
      have h4 : ([1, 2, 6, 9] : List ℤ).length = 4 := rfl
      omega
    simp only [A047396.P3219746775049119401.a]
    rw [SequenceMachineLib.rec_of_le _ _ hlen]
    dsimp only
    rw [if_pos (show k - 1 < k by omega), if_pos (show k - 3 < k by omega), if_pos (show k - 4 < k by omega)]
  have hseq : ∀ k : ℕ, A047396.P3219746775049119401.a k = ((8 * (k / 3) + (if k % 3 = 0 then 1 else if k % 3 = 1 then 2 else 6) : ℕ) : ℤ) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k IH =>
      by_cases hk : k < 4
      · interval_cases k <;> norm_num [A047396.P3219746775049119401.a, SequenceMachineLib.rec_of_lt]
      · have hk4 : 4 ≤ k := by omega
        rw [hrec k hk4, IH (k - 1) (by omega), IH (k - 3) (by omega), IH (k - 4) (by omega)]
        by_cases h0 : k % 3 = 0
        · have e1 : (k - 1) % 3 = 2 := by omega
          have e3 : (k - 3) % 3 = 0 := by omega
          have e4 : (k - 4) % 3 = 2 := by omega
          simp [e1, e3, e4, h0]
          push_cast
          omega
        · by_cases h1 : k % 3 = 1
          · have e1 : (k - 1) % 3 = 0 := by omega
            have e3 : (k - 3) % 3 = 1 := by omega
            have e4 : (k - 4) % 3 = 0 := by omega
            simp [e1, e3, e4, h0, h1]
            push_cast
            omega
          · have h2 : k % 3 = 2 := by omega
            have e1 : (k - 1) % 3 = 1 := by omega
            have e3 : (k - 3) % 3 = 2 := by omega
            have e4 : (k - 4) % 3 = 1 := by omega
            simp [e1, e3, e4, h0, h1, h2]
            push_cast
            omega
  intro n
  have hA : A047396 (n + 1) = A047396.P3219746775049119401.a n := by
    simp [A047396]
  rw [ha_eq n, hnth n, hA, hseq n]
