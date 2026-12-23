import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[comp[or(3, n)]+n-3]` -/
theorem A047371.P17770890144882854495.correct : A047371.P17770890144882854495.Spec := by
  classical
  have hlor : ∀ X : ℕ, Nat.lor 3 X = 4 * (X / 4) + 3 := by
    intro X
    apply Nat.eq_of_testBit_eq
    intro i
    show ((3 : ℕ) ||| X).testBit i = (4 * (X / 4) + 3).testBit i
    rw [Nat.testBit_lor]
    cases i with
    | zero =>
      have hodd : Odd (4 * (X / 4) + 3) := ⟨2 * (X / 4) + 1, by ring⟩
      have hmod : (4 * (X / 4) + 3) % 2 = 1 := by omega
      simp [hodd, hmod]
    | succ i =>
      cases i with
      | zero =>
        have e1 : (3 : ℕ) / 2 = 1 := rfl
        have e2 : (4 * (X / 4) + 3) / 2 = 2 * (X / 4) + 1 := by omega
        have hodd : Odd (2 * (X / 4) + 1) := ⟨X / 4, by ring⟩
        simp only [Nat.testBit_succ, e1, e2]
        simp [hodd]
      | succ i =>
        have e1 : (3 : ℕ) / 2 = 1 := rfl
        have f1 : (3 : ℕ) / 2 / 2 = 0 := rfl
        have e2 : (4 * (X / 4) + 3) / 2 = 2 * (X / 4) + 1 := by omega
        have e3 : (2 * (X / 4) + 1) / 2 = X / 4 := by omega
        have e4 : X / 2 / 2 = X / 4 := by omega
        simp only [Nat.testBit_succ, e1, f1, e2, e3, e4]
        simp
  have hf2 : ∀ j, P17770890144882854495.f2 j = 4 * (j / 4) + 3 := by
    intro j
    simp only [P17770890144882854495.f2, SequenceMachineLib.memo_apply]
    rw [hlor j]
  have hp2 : ∀ x : ℕ, (∀ j, P17770890144882854495.f2 j ≠ x) ↔ x % 4 ≠ 3 := by
    intro x
    constructor
    · intro h hx
      apply h x
      rw [hf2]
      omega
    · intro hx j hj
      apply hx
      rw [← hj, hf2]
      omega
  have hcount2 : ∀ m : ℕ, Nat.count (fun x => ∀ j, P17770890144882854495.f2 j ≠ x) m = m - m / 4 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      by_cases hm : ∀ j, P17770890144882854495.f2 j ≠ m
      · rw [if_pos hm]
        have hm4 : m % 4 ≠ 3 := (hp2 m).mp hm
        omega
      · rw [if_neg hm]
        have hm4 : m % 4 = 3 := by
          by_contra hne
          exact hm ((hp2 m).mpr hne)
        omega
  have hinf2 : {x : ℕ | ∀ j, P17770890144882854495.f2 j ≠ x}.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro a
    refine ⟨4 * (a + 1), ?_, by omega⟩
    apply (hp2 _).mpr
    omega
  have hcform : ∀ n : ℕ, Nat.nth (fun x => ∀ j, P17770890144882854495.f2 j ≠ x) n = 4 * (n / 3) + n % 3 := by
    intro n
    have hmem := Nat.nth_mem_of_infinite hinf2 n
    have hm : (Nat.nth (fun x => ∀ j, P17770890144882854495.f2 j ≠ x) n) % 4 ≠ 3 := (hp2 _).mp hmem
    have hc := Nat.count_nth_of_infinite hinf2 n
    rw [hcount2] at hc
    omega
  have hf1eq : ∀ j : ℕ, P17770890144882854495.f1 j = ((4 * (j / 3) + j % 3 : ℕ) : ℤ) + (j : ℤ) - 3 := by
    intro j
    simp only [P17770890144882854495.f1, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    rw [hcform j]
    ring
  have hpa : ∀ x : ℕ, (∀ j, P17770890144882854495.f1 j ≠ (x : ℤ)) ↔ x % 7 ≠ 1 ∧ x % 7 ≠ 4 ∧ x % 7 ≠ 6 := by
    intro x
    constructor
    · intro h
      refine ⟨?_, ?_, ?_⟩
      · intro hx
        have hkex : ∃ k, x = 7 * k + 1 := ⟨x / 7, by omega⟩
        obtain ⟨k, hk⟩ := hkex
        apply h (3 * k + 2)
        rw [hf1eq]
        have hd : (3 * k + 2) / 3 = k := by omega
        have hm : (3 * k + 2) % 3 = 2 := by omega
        rw [hd, hm, hk]
        push_cast
        ring
      · intro hx
        have hkex : ∃ k, x = 7 * k + 4 := ⟨x / 7, by omega⟩
        obtain ⟨k, hk⟩ := hkex
        apply h (3 * k + 3)
        rw [hf1eq]
        have hd : (3 * k + 3) / 3 = k + 1 := by omega
        have hm : (3 * k + 3) % 3 = 0 := by omega
        rw [hd, hm, hk]
        push_cast
        ring
      · intro hx
        have hkex : ∃ k, x = 7 * k + 6 := ⟨x / 7, by omega⟩
        obtain ⟨k, hk⟩ := hkex
        apply h (3 * k + 4)
        rw [hf1eq]
        have hd : (3 * k + 4) / 3 = k + 1 := by omega
        have hm : (3 * k + 4) % 3 = 1 := by omega
        rw [hd, hm, hk]
        push_cast
        ring
    · intro hx j hj
      obtain ⟨hx1, hx4, hx6⟩ := hx
      have hj3 : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
      rcases hj3 with hcase | hcase | hcase
      · have hfj : P17770890144882854495.f1 j = 7 * ((j / 3 : ℕ) : ℤ) - 3 := by
          rw [hf1eq]
          push_cast
          omega
        rw [hfj] at hj
        omega
      · have hfj : P17770890144882854495.f1 j = 7 * ((j / 3 : ℕ) : ℤ) - 1 := by
          rw [hf1eq]
          push_cast
          omega
        rw [hfj] at hj
        omega
      · have hfj : P17770890144882854495.f1 j = 7 * ((j / 3 : ℕ) : ℤ) + 1 := by
          rw [hf1eq]
          push_cast
          omega
        rw [hfj] at hj
        omega
  have hcounta : ∀ m : ℕ, Nat.count (fun x => ∀ j, P17770890144882854495.f1 j ≠ (x : ℤ)) m = m - (3 * m + 1) / 7 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      by_cases hm : ∀ j, P17770890144882854495.f1 j ≠ (m : ℤ)
      · rw [if_pos hm]
        have hm7 := (hpa m).mp hm
        obtain ⟨hm1, hm4, hm6⟩ := hm7
        have hres : m % 7 = 0 ∨ m % 7 = 2 ∨ m % 7 = 3 ∨ m % 7 = 5 := by omega
        rcases hres with hr | hr | hr | hr <;> omega
      · rw [if_neg hm]
        have hm7 : m % 7 = 1 ∨ m % 7 = 4 ∨ m % 7 = 6 := by
          by_contra hc
          push_neg at hc
          exact hm ((hpa m).mpr hc)
        rcases hm7 with hr | hr | hr <;> omega
  have hinfa : {x : ℕ | ∀ j, P17770890144882854495.f1 j ≠ (x : ℤ)}.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro a
    refine ⟨7 * (a + 1), ?_, by omega⟩
    apply (hpa _).mpr
    refine ⟨?_, ?_, ?_⟩ <;> omega
  have haform : ∀ n : ℕ, P17770890144882854495.a n = 7 * (n / 4) + n % 4 + (n % 4 + 1) / 2 := by
    intro n
    have ha_eq : P17770890144882854495.a n = Nat.nth (fun x => ∀ j, P17770890144882854495.f1 j ≠ (x : ℤ)) n := by
      simp only [P17770890144882854495.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    rw [ha_eq]
    have hmem := Nat.nth_mem_of_infinite hinfa n
    have hm := (hpa _).mp hmem
    obtain ⟨hm1, hm4, hm6⟩ := hm
    have hc := Nat.count_nth_of_infinite hinfa n
    rw [hcounta] at hc
    have hyres : (Nat.nth (fun x => ∀ j, P17770890144882854495.f1 j ≠ (x : ℤ)) n) % 7 = 0 ∨ (Nat.nth (fun x => ∀ j, P17770890144882854495.f1 j ≠ (x : ℤ)) n) % 7 = 2 ∨ (Nat.nth (fun x => ∀ j, P17770890144882854495.f1 j ≠ (x : ℤ)) n) % 7 = 3 ∨ (Nat.nth (fun x => ∀ j, P17770890144882854495.f1 j ≠ (x : ℤ)) n) % 7 = 5 := by omega
    have hnres : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases hyres with hr | hr | hr | hr <;> rcases hnres with hn | hn | hn | hn <;> omega
  have hrec : ∀ n : ℕ, A047371.P266571998249854504.a n = ((7 * (n / 4) + n % 4 + (n % 4 + 1) / 2 : ℕ) : ℤ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 5
      · interval_cases n <;> norm_num [A047371.P266571998249854504.a, SequenceMachineLib.rec_of_lt]
      · have hn5 : 5 ≤ n := by omega
        have hstep : A047371.P266571998249854504.a n = A047371.P266571998249854504.a (n - 1) + A047371.P266571998249854504.a (n - 4) - A047371.P266571998249854504.a (n - 5) := by
          unfold A047371.P266571998249854504.a
          rw [SequenceMachineLib.rec_of_le [(0 : ℤ), 2, 3, 5, 7] (fun (n : ℕ) (a : ℕ → ℤ) => a (n - 1) + a (n - 4) - a (n - 5)) (n := n) (by simp; omega)]
          simp [show n - 1 < n by omega, show n - 4 < n by omega, show n - 5 < n by omega]
        rw [hstep, ih (n - 1) (by omega), ih (n - 4) (by omega), ih (n - 5) (by omega)]
        push_cast
        have hnres : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
        rcases hnres with hr | hr | hr | hr <;> omega
  intro n
  rw [haform n]
  have htarget : A047371 (n + 1) = ((7 * (n / 4) + n % 4 + (n % 4 + 1) / 2 : ℕ) : ℤ) := by
    have h1 : A047371 (n + 1) = A047371.P266571998249854504.a n := by simp [A047371]
    rw [h1]
    exact hrec n
  rw [htarget]
