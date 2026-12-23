import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `eq[n+6, or(6, n)]` -/
theorem A047393.P5374246107219614480.correct : A047393.P5374246107219614480.Spec := by
  intro n
  have hlor : ∀ a b i : ℕ, (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := by
    intro a b i
    exact Nat.testBit_lor a b i
  have Hlow : ∀ x i : ℕ, i < 3 → x.testBit i = (x % 8).testBit i := by
    intro x i hi
    have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi_cases with rfl | rfl | rfl
    · have hm : x % 2 = (x % 8) % 2 := by omega
      simp only [Nat.testBit_zero]
      rw [hm]
    · have hm : (x / 2) % 2 = ((x % 8) / 2) % 2 := by omega
      have e1 : x.testBit 1 = (x / 2).testBit 0 := Nat.testBit_succ _ _
      have e2 : (x % 8).testBit 1 = ((x % 8) / 2).testBit 0 := Nat.testBit_succ _ _
      rw [e1, e2]
      simp only [Nat.testBit_zero]
      rw [hm]
    · have hm : (x / 2 / 2) % 2 = ((x % 8) / 2 / 2) % 2 := by omega
      have e1 : x.testBit 2 = (x / 2).testBit 1 := Nat.testBit_succ _ _
      have e2 : (x / 2).testBit 1 = (x / 2 / 2).testBit 0 := Nat.testBit_succ _ _
      have e3 : (x % 8).testBit 2 = ((x % 8) / 2).testBit 1 := Nat.testBit_succ _ _
      have e4 : ((x % 8) / 2).testBit 1 = ((x % 8) / 2 / 2).testBit 0 := Nat.testBit_succ _ _
      rw [e1, e2, e3, e4]
      simp only [Nat.testBit_zero]
      rw [hm]
  have Hhigh : ∀ x i : ℕ, x.testBit (i + 3) = (x / 8).testBit i := by
    intro x i
    have e1 : x.testBit (i + 3) = (x / 2).testBit (i + 2) := Nat.testBit_succ _ _
    have e2 : (x / 2).testBit (i + 2) = (x / 2 / 2).testBit (i + 1) := Nat.testBit_succ _ _
    have e3 : (x / 2 / 2).testBit (i + 1) = (x / 2 / 2 / 2).testBit i := Nat.testBit_succ _ _
    have hd : x / 2 / 2 / 2 = x / 8 := by omega
    rw [e1, e2, e3, hd]
  have h6high : ∀ i : ℕ, (6 : ℕ).testBit (i + 3) = false := by
    intro i
    rw [Hhigh]
    have h68 : (6 : ℕ) / 8 = 0 := by decide
    rw [h68]
    simp
  have hs_lt : ∀ r : ℕ, r < 8 → Nat.lor 6 r < 8 := by
    intro r hr
    have heq : Nat.lor 6 r = (Nat.lor 6 r) % 8 := by
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases hi : i < 3
      · exact Hlow _ _ hi
      · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 3 := ⟨i - 3, by omega⟩
        have h6 : (6 : ℕ).testBit (i' + 3) = false := h6high i'
        have hrb : r.testBit (i' + 3) = false := by
          rw [Hhigh]
          have hr8 : r / 8 = 0 := by omega
          rw [hr8]
          simp
        have hmb : ((Nat.lor 6 r) % 8).testBit (i' + 3) = false := by
          rw [Hhigh]
          have hm8 : ((Nat.lor 6 r) % 8) / 8 = 0 := by omega
          rw [hm8]
          simp
        simp only [hlor, h6, hrb, hmb, Bool.false_or]
    have hlt : (Nat.lor 6 r) % 8 < 8 := Nat.mod_lt _ (by norm_num)
    rw [heq]
    exact hlt
  have hdecomp : ∀ j : ℕ, Nat.lor 6 j = 8 * (j / 8) + Nat.lor 6 (j % 8) := by
    intro j
    have hslt : Nat.lor 6 (j % 8) < 8 := hs_lt _ (Nat.mod_lt _ (by norm_num))
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < 3
    · have hleft : (Nat.lor 6 j).testBit i = ((6 : ℕ).testBit i || (j % 8).testBit i) := by
        rw [hlor, Hlow j i hi]
      have hright : (8 * (j / 8) + Nat.lor 6 (j % 8)).testBit i = (Nat.lor 6 (j % 8)).testBit i := by
        have hmod : (8 * (j / 8) + Nat.lor 6 (j % 8)) % 8 = (Nat.lor 6 (j % 8)) % 8 := by omega
        have h1 := Hlow (8 * (j / 8) + Nat.lor 6 (j % 8)) i hi
        have h2 := Hlow (Nat.lor 6 (j % 8)) i hi
        rw [h1, hmod, ← h2]
      rw [hleft, hright, hlor]
    · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 3 := ⟨i - 3, by omega⟩
      have hleft : (Nat.lor 6 j).testBit (i' + 3) = (j / 8).testBit i' := by
        rw [hlor, h6high i', Bool.false_or, Hhigh j i']
      have hright : (8 * (j / 8) + Nat.lor 6 (j % 8)).testBit (i' + 3) = (j / 8).testBit i' := by
        rw [Hhigh]
        have hdiv : (8 * (j / 8) + Nat.lor 6 (j % 8)) / 8 = j / 8 := by omega
        rw [hdiv]
      rw [hleft, hright]
  have hfin1 : ∀ r : ℕ, r < 8 → r + 6 = Nat.lor 6 r → r ≤ 1 := by
    intro r hr h
    have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd h (by decide) | decide
  have hfin2 : ∀ r : ℕ, r ≤ 1 → r + 6 = Nat.lor 6 r := by
    intro r hr
    have hcases : r = 0 ∨ r = 1 := by omega
    rcases hcases with rfl | rfl <;> decide
  have hp_iff : ∀ j : ℕ, (j + 6 = Nat.lor 6 j) ↔ j % 8 ≤ 1 := by
    intro j
    rw [hdecomp j]
    have hsum : j + 6 = 8 * (j / 8) + ((j % 8) + 6) := by omega
    rw [hsum]
    constructor
    · intro h
      have h2 : (j % 8) + 6 = Nat.lor 6 (j % 8) := by omega
      exact hfin1 _ (Nat.mod_lt _ (by norm_num)) h2
    · intro h
      have h2 := hfin2 _ h
      omega
  set b : ℕ := 8 * (n / 2) + (n % 2) with hb_def
  have hcount_all : ∀ m : ℕ, Nat.count (fun j => j + 6 = Nat.lor 6 j) m = 2 * (m / 8) + min (m % 8) 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      by_cases hp : (fun j => j + 6 = Nat.lor 6 j) m
      · rw [if_pos hp]
        have hm := (hp_iff m).mp hp
        omega
      · rw [if_neg hp]
        have hm : ¬ m % 8 ≤ 1 := fun h => hp ((hp_iff m).mpr h)
        omega
  have hbmod : b % 8 = n % 2 := by
    rw [hb_def]
    omega
  have hbdiv : b / 8 = n / 2 := by
    rw [hb_def]
    omega
  have hcount_b : Nat.count (fun j => j + 6 = Nat.lor 6 j) b = n := by
    rw [hcount_all b, hbdiv, hbmod]
    omega
  have hp_b : (fun j => j + 6 = Nat.lor 6 j) b := by
    apply (hp_iff b).mpr
    rw [hbmod]
    omega
  have hnth_nat : Nat.nth (fun j => j + 6 = Nat.lor 6 j) n = b := by
    have h := Nat.nth_count (p := fun j => j + 6 = Nat.lor 6 j) hp_b
    rw [hcount_b] at h
    exact h
  have hfun : (fun j => P5374246107219614480.f1 j = P5374246107219614480.f2 j) = (fun j => j + 6 = Nat.lor 6 j) := by
    funext j
    simp only [P5374246107219614480.f1, P5374246107219614480.f2, SequenceMachineLib.memo_apply]
  have hnth_seq : SequenceMachineLib.nth (fun j => P5374246107219614480.f1 j = P5374246107219614480.f2 j) n = b := by
    rw [SequenceMachineLib.nth_eq, hfun]
    exact hnth_nat
  have h0 : P14045623607863787034.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 1] (fun n a => a (n - 2) + 8) (n := 0) (by decide)
    exact h
  have h1 : P14045623607863787034.a 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 1] (fun n a => a (n - 2) + 8) (n := 1) (by decide)
    exact h
  have hsucc2 : ∀ k : ℕ, P14045623607863787034.a (k + 2) = P14045623607863787034.a k + 8 := by
    intro k
    have h := SequenceMachineLib.rec_of_le (α := ℕ) [0, 1] (fun n a => a (n - 2) + 8) (n := k + 2) (by
      show (2 : ℕ) ≤ k + 2
      omega)
    simp only [P14045623607863787034.a]
    rw [h]
    simp
  have hA2 : ∀ k : ℕ, P14045623607863787034.a k = 8 * (k / 2) + (k % 2) ∧ P14045623607863787034.a (k + 1) = 8 * ((k + 1) / 2) + ((k + 1) % 2) := by
    intro k
    induction k with
    | zero =>
      constructor
      · simp [h0]
      · simp [h1]
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have e : P14045623607863787034.a (k + 1 + 1) = P14045623607863787034.a k + 8 := hsucc2 k
      rw [e, ih.1]
      omega
  have hA : ∀ k : ℕ, P14045623607863787034.a k = 8 * (k / 2) + (k % 2) := fun k => (hA2 k).1
  simp only [P5374246107219614480.a, A047393, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  rw [hnth_seq, hA n, hb_def]
