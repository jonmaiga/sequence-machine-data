import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `eq[n, or(2, n)]+n` -/
theorem A047235.P16147847969347527129.correct : A047235.P16147847969347527129.Spec := by
  have hbit : ∀ j : ℕ, j.testBit 1 = true ↔ j % 4 = 2 ∨ j % 4 = 3 := by
    intro j
    have h1 : j.testBit 1 = (j / 2).testBit 0 := by
      simpa using Nat.testBit_succ j 0
    rw [h1]
    constructor
    · intro h
      simp [Nat.testBit_zero] at h
      omega
    · intro h
      have hodd : Odd (j / 2) := ⟨j / 4, by omega⟩
      have hmod : (j / 2) % 2 = 1 := by omega
      simp [Nat.testBit_zero, hodd, hmod]
  have h21 : (2 : ℕ).testBit 1 = true := by decide
  have htwo : ∀ i : ℕ, i ≠ 1 → (2 : ℕ).testBit i = false := by
    intro i hi
    cases i with
    | zero => decide
    | succ i =>
      cases i with
      | zero => exact absurd rfl hi
      | succ i => simp [Nat.testBit_succ]
  have hp : ∀ j : ℕ, (P16147847969347527129.f1 j = P16147847969347527129.f2 j) ↔
      j % 4 = 2 ∨ j % 4 = 3 := by
    intro j
    simp only [P16147847969347527129.f1, P16147847969347527129.f2,
      SequenceMachineLib.memo_apply]
    constructor
    · intro h
      apply (hbit j).mp
      rw [h]
      show ((2 : ℕ) ||| j).testBit 1 = true
      rw [Nat.testBit_lor]
      simp [h21]
    · intro h
      have hbitj : j.testBit 1 = true := (hbit j).mpr h
      apply Nat.eq_of_testBit_eq
      intro i
      show j.testBit i = ((2 : ℕ) ||| j).testBit i
      rw [Nat.testBit_lor]
      by_cases hi : i = 1
      · subst hi
        simp [hbitj, h21]
      · simp [htwo i hi]
  have hinf : {x : ℕ | P16147847969347527129.f1 x =
      P16147847969347527129.f2 x}.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro a
    refine ⟨4 * (a + 1) + 2, ?_, by omega⟩
    simp only [Set.mem_setOf_eq]
    apply (hp _).mpr
    omega
  have hcount : ∀ m : ℕ, Nat.count (fun j => P16147847969347527129.f1 j =
      P16147847969347527129.f2 j) m = 2 * (m / 4) + (m % 4 - 2) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      by_cases hm : P16147847969347527129.f1 m = P16147847969347527129.f2 m
      · rw [if_pos hm]
        have hm4 := (hp m).mp hm
        omega
      · rw [if_neg hm]
        have hm4 : ¬ (m % 4 = 2 ∨ m % 4 = 3) := by
          intro h
          exact hm ((hp m).mpr h)
        omega
  have hyformula : ∀ n : ℕ, Nat.nth (fun j => P16147847969347527129.f1 j =
      P16147847969347527129.f2 j) n + n =
      if n % 2 = 0 then 3 * n + 2 else 3 * n + 1 := by
    intro n
    have hmem := Nat.nth_mem_of_infinite hinf n
    have hmod := (hp _).mp hmem
    have hc := Nat.count_nth_of_infinite hinf n
    rw [hcount] at hc
    by_cases hn : n % 2 = 0
    · rw [if_pos hn]
      omega
    · rw [if_neg hn]
      omega
  have hB0 : A047235.P5560758299185322021.a 0 = 2 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [2]
      (fun n a => (6 * n : ℤ) - a (n - 1))
      (show 0 < ([2] : List ℤ).length by simp)
    simpa [A047235.P5560758299185322021.a] using h
  have hBsucc : ∀ n : ℕ, A047235.P5560758299185322021.a (n + 1) =
      6 * ((n + 1 : ℕ) : ℤ) - A047235.P5560758299185322021.a n := by
    intro n
    have h := SequenceMachineLib.rec_of_le (α := ℤ) [2]
      (fun n a => (6 * n : ℤ) - a (n - 1))
      (show ([2] : List ℤ).length ≤ n + 1 by simp)
    simp only [A047235.P5560758299185322021.a]
    rw [h]
    simp
  have hBformula : ∀ n : ℕ, A047235.P5560758299185322021.a n =
      if n % 2 = 0 then 3 * (n : ℤ) + 2 else 3 * (n : ℤ) + 1 := by
    intro n
    induction n with
    | zero => simp [hB0]
    | succ n ih =>
      rw [hBsucc n, ih]
      split_ifs <;> omega
  intro n
  have ha : ∀ k : ℕ, P16147847969347527129.a k =
      Nat.nth (fun j => P16147847969347527129.f1 j =
        P16147847969347527129.f2 j) k + k := by
    intro k
    simp only [P16147847969347527129.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
  have hA : A047235 (n + 1) = A047235.P5560758299185322021.a n := by
    simp [A047235]
  rw [hA, ha n, hBformula n, hyformula n]
  split_ifs <;> omega
