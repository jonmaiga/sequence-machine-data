import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `record[2*n+1-and(3, n+1)!]` -/
theorem A047394.P13009250635896372836.correct : A047394.P13009250635896372836.Spec := by
  have hland4 : ∀ m r : ℕ, r < 4 → Nat.land 3 (4 * m + r) = r := by
    intro m r hr
    have htest : ∀ a b i : ℕ, (Nat.land a b).testBit i = (a.testBit i && b.testBit i) :=
      fun a b i => Nat.testBit_land a b i
    apply Nat.eq_of_testBit_eq
    intro i
    rw [htest]
    cases i with
    | zero =>
      have h1 : (4 * m + r) % 2 = r % 2 := by omega
      simp [h1]
    | succ i =>
      cases i with
      | zero =>
        have hdiv : ((4 * m + r) / 2) % 2 = (r / 2) % 2 := by omega
        simp [Nat.testBit_succ, hdiv]
      | succ i =>
        have hr0 : r / 2 / 2 = 0 := by omega
        simp [Nat.testBit_succ, hr0]
  have hf : ∀ j : ℕ, P13009250635896372836.f1 j =
      (2 * (j : ℤ) + 1) - (Nat.factorial (Nat.land 3 (j + 1)) : ℤ) := by
    intro j
    simp only [P13009250635896372836.f1, SequenceMachineLib.memo_apply]
  have hf_le : ∀ j : ℕ, P13009250635896372836.f1 j ≤ 2 * (j : ℤ) := by
    intro j
    rw [hf j]
    have hpos : 0 < Nat.factorial (Nat.land 3 (j + 1)) := Nat.factorial_pos _
    omega
  have hf0 : ∀ m : ℕ, P13009250635896372836.f1 (4 * m) = 8 * (m : ℤ) := by
    intro m
    have hl : Nat.land 3 (4 * m + 1) = 1 := hland4 m 1 (by omega)
    have hfact : Nat.factorial 1 = 1 := rfl
    rw [hf (4 * m), hl, hfact]
    push_cast
    ring
  have hf1 : ∀ m : ℕ, P13009250635896372836.f1 (4 * m + 1) = 8 * (m : ℤ) + 1 := by
    intro m
    have hl : Nat.land 3 (4 * m + 1 + 1) = 2 := by
      have e : 4 * m + 1 + 1 = 4 * m + 2 := by ring
      rw [e]
      exact hland4 m 2 (by omega)
    have hfact : Nat.factorial 2 = 2 := rfl
    rw [hf (4 * m + 1), hl, hfact]
    push_cast
    ring
  have hf2 : ∀ m : ℕ, P13009250635896372836.f1 (4 * m + 2) = 8 * (m : ℤ) - 1 := by
    intro m
    have hl : Nat.land 3 (4 * m + 2 + 1) = 3 := by
      have e : 4 * m + 2 + 1 = 4 * m + 3 := by ring
      rw [e]
      exact hland4 m 3 (by omega)
    have hfact : Nat.factorial 3 = 6 := rfl
    rw [hf (4 * m + 2), hl, hfact]
    push_cast
    ring
  have hf3 : ∀ m : ℕ, P13009250635896372836.f1 (4 * m + 3) = 8 * (m : ℤ) + 6 := by
    intro m
    have hl : Nat.land 3 (4 * m + 3 + 1) = 0 := by
      have e : 4 * m + 3 + 1 = 4 * (m + 1) + 0 := by ring
      rw [e]
      exact hland4 (m + 1) 0 (by omega)
    have hfact : Nat.factorial 0 = 1 := rfl
    rw [hf (4 * m + 3), hl, hfact]
    push_cast
    ring
  have hp_iff : ∀ j : ℕ,
      (∀ l < j, P13009250635896372836.f1 l < P13009250635896372836.f1 j) ↔ j % 4 ≠ 2 := by
    intro j
    constructor
    · intro hj
      by_contra hne
      have hjmod : j % 4 = 2 := by omega
      obtain ⟨m, rfl⟩ : ∃ m, j = 4 * m + 2 := ⟨j / 4, by omega⟩
      have hlt := hj (4 * m + 1) (by omega)
      rw [hf1 m, hf2 m] at hlt
      omega
    · intro hjmod l hl
      have hle := hf_le l
      have hcases : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 3 := by omega
      rcases hcases with h | h | h
      · obtain ⟨m, rfl⟩ : ∃ m, j = 4 * m := ⟨j / 4, by omega⟩
        rw [hf0 m]
        omega
      · obtain ⟨m, rfl⟩ : ∃ m, j = 4 * m + 1 := ⟨j / 4, by omega⟩
        rw [hf1 m]
        omega
      · obtain ⟨m, rfl⟩ : ∃ m, j = 4 * m + 3 := ⟨j / 4, by omega⟩
        rw [hf3 m]
        omega
  have hcount : ∀ m : ℕ,
      Nat.count (fun j => ∀ l < j, P13009250635896372836.f1 l < P13009250635896372836.f1 j) m =
        m - (m + 1) / 4 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      simp only [hp_iff]
      split_ifs <;> omega
  have hnth0 : ∀ m : ℕ,
      Nat.nth (fun j => ∀ l < j, P13009250635896372836.f1 l < P13009250635896372836.f1 j) (3 * m) =
        4 * m := by
    intro m
    have hrec : ∀ l < 4 * m,
        P13009250635896372836.f1 l < P13009250635896372836.f1 (4 * m) :=
      (hp_iff (4 * m)).mpr (by omega)
    have hcnt : Nat.count
        (fun j => ∀ l < j, P13009250635896372836.f1 l < P13009250635896372836.f1 j) (4 * m) =
        3 * m := by
      rw [hcount]
      omega
    have h := Nat.nth_count
      (p := fun j => ∀ l < j, P13009250635896372836.f1 l < P13009250635896372836.f1 j) hrec
    rw [hcnt] at h
    exact h
  have hnth1 : ∀ m : ℕ,
      Nat.nth (fun j => ∀ l < j, P13009250635896372836.f1 l < P13009250635896372836.f1 j) (3 * m + 1) =
        4 * m + 1 := by
    intro m
    have hrec : ∀ l < 4 * m + 1,
        P13009250635896372836.f1 l < P13009250635896372836.f1 (4 * m + 1) :=
      (hp_iff (4 * m + 1)).mpr (by omega)
    have hcnt : Nat.count
        (fun j => ∀ l < j, P13009250635896372836.f1 l < P13009250635896372836.f1 j) (4 * m + 1) =
        3 * m + 1 := by
      rw [hcount]
      omega
    have h := Nat.nth_count
      (p := fun j => ∀ l < j, P13009250635896372836.f1 l < P13009250635896372836.f1 j) hrec
    rw [hcnt] at h
    exact h
  have hnth2 : ∀ m : ℕ,
      Nat.nth (fun j => ∀ l < j, P13009250635896372836.f1 l < P13009250635896372836.f1 j) (3 * m + 2) =
        4 * m + 3 := by
    intro m
    have hrec : ∀ l < 4 * m + 3,
        P13009250635896372836.f1 l < P13009250635896372836.f1 (4 * m + 3) :=
      (hp_iff (4 * m + 3)).mpr (by omega)
    have hcnt : Nat.count
        (fun j => ∀ l < j, P13009250635896372836.f1 l < P13009250635896372836.f1 j) (4 * m + 3) =
        3 * m + 2 := by
      rw [hcount]
      omega
    have h := Nat.nth_count
      (p := fun j => ∀ l < j, P13009250635896372836.f1 l < P13009250635896372836.f1 j) hrec
    rw [hcnt] at h
    exact h
  have ha0 : ∀ m : ℕ, P13009250635896372836.a (3 * m) = 8 * (m : ℤ) := by
    intro m
    simp only [P13009250635896372836.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq, hnth0 m]
    exact hf0 m
  have ha1 : ∀ m : ℕ, P13009250635896372836.a (3 * m + 1) = 8 * (m : ℤ) + 1 := by
    intro m
    simp only [P13009250635896372836.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq, hnth1 m]
    exact hf1 m
  have ha2 : ∀ m : ℕ, P13009250635896372836.a (3 * m + 2) = 8 * (m : ℤ) + 6 := by
    intro m
    simp only [P13009250635896372836.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq, hnth2 m]
    exact hf3 m
  have hB0 : A047394.P528486563902415208.a 0 = 0 := by
    have hlt : (0 : ℕ) < ([0, 1, 6, 8] : List ℤ).length := by decide
    simp only [A047394.P528486563902415208.a]
    rw [SequenceMachineLib.rec_of_lt _ _ hlt]
    simp
  have hB1 : A047394.P528486563902415208.a 1 = 1 := by
    have hlt : (1 : ℕ) < ([0, 1, 6, 8] : List ℤ).length := by decide
    simp only [A047394.P528486563902415208.a]
    rw [SequenceMachineLib.rec_of_lt _ _ hlt]
    simp
  have hB2 : A047394.P528486563902415208.a 2 = 6 := by
    have hlt : (2 : ℕ) < ([0, 1, 6, 8] : List ℤ).length := by decide
    simp only [A047394.P528486563902415208.a]
    rw [SequenceMachineLib.rec_of_lt _ _ hlt]
    simp
  have hB3 : A047394.P528486563902415208.a 3 = 8 := by
    have hlt : (3 : ℕ) < ([0, 1, 6, 8] : List ℤ).length := by decide
    simp only [A047394.P528486563902415208.a]
    rw [SequenceMachineLib.rec_of_lt _ _ hlt]
    simp
  have hBrec : ∀ n : ℕ, 4 ≤ n →
      A047394.P528486563902415208.a n =
        A047394.P528486563902415208.a (n - 1) +
          A047394.P528486563902415208.a (n - 3) -
          A047394.P528486563902415208.a (n - 4) := by
    intro n hn
    have h1 : n - 1 < n := by omega
    have h2 : n - 3 < n := by omega
    have h3 : n - 4 < n := by omega
    simp only [A047394.P528486563902415208.a]
    rw [SequenceMachineLib.rec_of_le _ _ (by simpa using hn)]
    simp [h1, h2, h3]
  have hE0 : ∀ m : ℕ,
      (if (3 * m) % 3 = 0 then 8 * (((3 * m) / 3 : ℕ) : ℤ)
       else if (3 * m) % 3 = 1 then 8 * (((3 * m) / 3 : ℕ) : ℤ) + 1
       else 8 * (((3 * m) / 3 : ℕ) : ℤ) + 6) = 8 * (m : ℤ) := by
    intro m
    have hmod : (3 * m) % 3 = 0 := by omega
    have hdiv : (3 * m) / 3 = m := by omega
    simp [hmod, hdiv]
  have hE1 : ∀ m : ℕ,
      (if (3 * m + 1) % 3 = 0 then 8 * (((3 * m + 1) / 3 : ℕ) : ℤ)
       else if (3 * m + 1) % 3 = 1 then 8 * (((3 * m + 1) / 3 : ℕ) : ℤ) + 1
       else 8 * (((3 * m + 1) / 3 : ℕ) : ℤ) + 6) = 8 * (m : ℤ) + 1 := by
    intro m
    have hne0 : ¬ (3 * m + 1) % 3 = 0 := by omega
    have hmod : (3 * m + 1) % 3 = 1 := by omega
    have hdiv : (3 * m + 1) / 3 = m := by omega
    simp [hne0, hmod, hdiv]
  have hE2 : ∀ m : ℕ,
      (if (3 * m + 2) % 3 = 0 then 8 * (((3 * m + 2) / 3 : ℕ) : ℤ)
       else if (3 * m + 2) % 3 = 1 then 8 * (((3 * m + 2) / 3 : ℕ) : ℤ) + 1
       else 8 * (((3 * m + 2) / 3 : ℕ) : ℤ) + 6) = 8 * (m : ℤ) + 6 := by
    intro m
    have hne0 : ¬ (3 * m + 2) % 3 = 0 := by omega
    have hne1 : ¬ (3 * m + 2) % 3 = 1 := by omega
    have hdiv : (3 * m + 2) / 3 = m := by omega
    simp [hne0, hne1, hdiv]
  have hBform : ∀ n : ℕ,
      A047394.P528486563902415208.a n =
        (if n % 3 = 0 then 8 * ((n / 3 : ℕ) : ℤ)
         else if n % 3 = 1 then 8 * ((n / 3 : ℕ) : ℤ) + 1
         else 8 * ((n / 3 : ℕ) : ℤ) + 6) := by
    intro n
    induction n using Nat.strong_induction_on
    rename_i n ih
    by_cases hnlt : n < 4
    · interval_cases n
      · rw [hB0]
        norm_num
      · rw [hB1]
        norm_num
      · rw [hB2]
        norm_num
      · rw [hB3]
        norm_num
    · have hn4 : 4 ≤ n := by omega
      have hcases : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
      rcases hcases with hmod | hmod | hmod
      · obtain ⟨m, rfl⟩ : ∃ m, n = 3 * m := ⟨n / 3, by omega⟩
        obtain ⟨t, rfl⟩ : ∃ t, m = t + 2 := ⟨m - 2, by omega⟩
        rw [hBrec _ (by omega), ih (3 * (t + 2) - 1) (by omega),
          ih (3 * (t + 2) - 3) (by omega), ih (3 * (t + 2) - 4) (by omega)]
        have e1 : 3 * (t + 2) - 1 = 3 * (t + 1) + 2 := by omega
        have e3 : 3 * (t + 2) - 3 = 3 * (t + 1) := by omega
        have e4 : 3 * (t + 2) - 4 = 3 * t + 2 := by omega
        rw [e1, e3, e4, hE0 (t + 2), hE2 (t + 1), hE0 (t + 1), hE2 t]
        push_cast
        ring
      · obtain ⟨m, rfl⟩ : ∃ m, n = 3 * m + 1 := ⟨n / 3, by omega⟩
        obtain ⟨t, rfl⟩ : ∃ t, m = t + 1 := ⟨m - 1, by omega⟩
        rw [hBrec _ (by omega), ih (3 * (t + 1) + 1 - 1) (by omega),
          ih (3 * (t + 1) + 1 - 3) (by omega), ih (3 * (t + 1) + 1 - 4) (by omega)]
        have e1 : 3 * (t + 1) + 1 - 1 = 3 * (t + 1) := by omega
        have e3 : 3 * (t + 1) + 1 - 3 = 3 * t + 1 := by omega
        have e4 : 3 * (t + 1) + 1 - 4 = 3 * t := by omega
        rw [e1, e3, e4, hE1 (t + 1), hE0 (t + 1), hE1 t, hE0 t]
        push_cast
        ring
      · obtain ⟨m, rfl⟩ : ∃ m, n = 3 * m + 2 := ⟨n / 3, by omega⟩
        obtain ⟨t, rfl⟩ : ∃ t, m = t + 1 := ⟨m - 1, by omega⟩
        rw [hBrec _ (by omega), ih (3 * (t + 1) + 2 - 1) (by omega),
          ih (3 * (t + 1) + 2 - 3) (by omega), ih (3 * (t + 1) + 2 - 4) (by omega)]
        have e1 : 3 * (t + 1) + 2 - 1 = 3 * (t + 1) + 1 := by omega
        have e3 : 3 * (t + 1) + 2 - 3 = 3 * t + 2 := by omega
        have e4 : 3 * (t + 1) + 2 - 4 = 3 * t + 1 := by omega
        rw [e1, e3, e4, hE2 (t + 1), hE1 (t + 1), hE2 t, hE1 t]
        push_cast
        ring
  intro n
  have htarget : A047394 (n + 1) =
      A047394.P528486563902415208.a n := by
    simp only [A047394]
    simp
  rw [htarget]
  have hcases : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hcases with hmod | hmod | hmod
  · obtain ⟨m, rfl⟩ : ∃ m, n = 3 * m := ⟨n / 3, by omega⟩
    rw [ha0 m, hBform (3 * m), hE0 m]
  · obtain ⟨m, rfl⟩ : ∃ m, n = 3 * m + 1 := ⟨n / 3, by omega⟩
    rw [ha1 m, hBform (3 * m + 1), hE1 m]
  · obtain ⟨m, rfl⟩ : ∃ m, n = 3 * m + 2 := ⟨n / 3, by omega⟩
    rw [ha2 m, hBform (3 * m + 2), hE2 m]
