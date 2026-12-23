import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `eq[n, or(5, n)]-(n+2)` -/
theorem A047230.P3316062660002944425.correct : A047230.P3316062660002944425.Spec := by
  have h2red : ∀ j : ℕ, j.testBit 2 = (j / 4).testBit 0 := by
    intro j
    show j.testBit (1 + 1) = (j / 4).testBit 0
    rw [Nat.testBit_succ]
    show (j / 2).testBit (0 + 1) = (j / 4).testBit 0
    rw [Nat.testBit_succ, Nat.div_div_eq_div_mul]
  have hbit0 : ∀ m : ℕ, m.testBit 0 = true ↔ m % 2 = 1 := by
    intro m
    constructor
    · intro h
      simp [Nat.testBit_zero] at h
      omega
    · intro h
      have hodd : Odd m := ⟨m / 2, by omega⟩
      simp [Nat.testBit_zero, hodd, h]
  have hbit2 : ∀ j : ℕ, j.testBit 2 = true ↔ (j / 4) % 2 = 1 := by
    intro j
    rw [h2red j]
    exact hbit0 (j / 4)
  have hfive0 : (5 : ℕ).testBit 0 = true := by decide
  have hfive2 : (5 : ℕ).testBit 2 = true := by decide
  have hfive_other : ∀ i : ℕ, i ≠ 0 → i ≠ 2 → (5 : ℕ).testBit i = false := by
    intro i hi0 hi2
    cases i with
    | zero => exact absurd rfl hi0
    | succ i =>
      cases i with
      | zero => decide
      | succ i =>
        cases i with
        | zero => exact absurd rfl hi2
        | succ i => simp [Nat.testBit_succ]
  have hp : ∀ j : ℕ, (P3316062660002944425.f1 j = P3316062660002944425.f2 j) ↔
      j % 8 = 5 ∨ j % 8 = 7 := by
    intro j
    simp only [P3316062660002944425.f1, P3316062660002944425.f2,
      SequenceMachineLib.memo_apply]
    constructor
    · intro h
      have hb0 : j.testBit 0 = true := by
        rw [h]
        show ((5 : ℕ) ||| j).testBit 0 = true
        simp [Nat.testBit_lor, hfive0]
      have hb2 : j.testBit 2 = true := by
        rw [h]
        show ((5 : ℕ) ||| j).testBit 2 = true
        simp [Nat.testBit_lor, hfive2]
      have h0 := (hbit0 j).mp hb0
      have h2 := (hbit2 j).mp hb2
      omega
    · intro h
      have hb0 : j.testBit 0 = true := (hbit0 j).mpr (by omega)
      have hb2 : j.testBit 2 = true := (hbit2 j).mpr (by omega)
      apply Nat.eq_of_testBit_eq
      intro i
      show j.testBit i = ((5 : ℕ) ||| j).testBit i
      rw [Nat.testBit_lor]
      by_cases hi0 : i = 0
      · subst hi0
        simp [hb0, hfive0]
      · by_cases hi2 : i = 2
        · subst hi2
          simp [hb2, hfive2]
        · simp [hfive_other i hi0 hi2]
  have hinf : {x : ℕ | P3316062660002944425.f1 x =
      P3316062660002944425.f2 x}.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro a
    refine ⟨8 * (a + 1) + 5, ?_, by omega⟩
    simp only [Set.mem_setOf_eq]
    apply (hp _).mpr
    omega
  have hcount : ∀ m : ℕ, Nat.count (fun j => P3316062660002944425.f1 j =
      P3316062660002944425.f2 j) m = 2 * (m / 8) + (m % 8) / 6 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      by_cases hm : P3316062660002944425.f1 m = P3316062660002944425.f2 m
      · rw [if_pos hm]
        have hm8 := (hp m).mp hm
        omega
      · rw [if_neg hm]
        have hm5 : m % 8 ≠ 5 := fun h => hm ((hp m).mpr (Or.inl h))
        have hm7 : m % 8 ≠ 7 := fun h => hm ((hp m).mpr (Or.inr h))
        omega
  have hyformula : ∀ n : ℕ, (Nat.nth (fun j => P3316062660002944425.f1 j =
      P3316062660002944425.f2 j) n : ℤ) - ((n : ℤ) + 2) =
      if n % 2 = 0 then 3 * (n : ℤ) + 3 else 3 * (n : ℤ) + 1 := by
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
  have hB0 : A047230.P12586353145580073766.a 0 = 3 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [3]
      (fun n a => (6 * (n + 1) : ℤ) - a (n - 1) - 5)
      (show 0 < ([3] : List ℤ).length by simp)
    simpa [A047230.P12586353145580073766.a] using h
  have hBsucc : ∀ n : ℕ, A047230.P12586353145580073766.a (n + 1) =
      6 * (((n + 1 : ℕ) : ℤ) + 1) - A047230.P12586353145580073766.a n - 5 := by
    intro n
    have h := SequenceMachineLib.rec_of_le (α := ℤ) [3]
      (fun n a => (6 * (n + 1) : ℤ) - a (n - 1) - 5)
      (show ([3] : List ℤ).length ≤ n + 1 by simp)
    simpa [A047230.P12586353145580073766.a] using h
  have hBformula : ∀ n : ℕ, A047230.P12586353145580073766.a n =
      if n % 2 = 0 then 3 * (n : ℤ) + 3 else 3 * (n : ℤ) + 1 := by
    intro n
    induction n with
    | zero => simp [hB0]
    | succ n ih =>
      rw [hBsucc n, ih]
      split_ifs <;> omega
  intro n
  have ha : ∀ k : ℕ, P3316062660002944425.a k =
      (Nat.nth (fun j => P3316062660002944425.f1 j =
        P3316062660002944425.f2 j) k : ℤ) - ((k : ℤ) + 2) := by
    intro k
    simp only [P3316062660002944425.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq] <;> push_cast <;> ring
  have hA : A047230 (n + 1) = A047230.P12586353145580073766.a n := by
    simp [A047230]
  rw [ha n, hA, hBformula n]
  have hy := hyformula n
  omega
