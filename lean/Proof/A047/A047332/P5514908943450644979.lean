import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[A047355(n+1)+1]` -/
theorem A047332.P5514908943450644979.correct : A047332.P5514908943450644979.Spec := by
  classical
  have hBstep : ∀ n, A047355.P9536349142779926897.a (n + 2) =
      A047355.P9536349142779926897.a n + 7 := by
    intro n
    have hlt : n < n + 2 := by omega
    have hsub : n + 2 - 2 = n := by omega
    have h := SequenceMachineLib.rec_of_le ([0, 3] : List ℕ)
      (fun n a => a (n - 2) + 7) (n := n + 2) (by
        have hlen : ([0, 3] : List ℕ).length = 2 := rfl
        omega)
    simpa [A047355.P9536349142779926897.a, hlt, hsub] using h
  have hB0 : A047355.P9536349142779926897.a 0 = 0 := by
    simp [A047355.P9536349142779926897.a, SequenceMachineLib.rec_of_lt]
  have hB1 : A047355.P9536349142779926897.a 1 = 3 := by
    simp [A047355.P9536349142779926897.a, SequenceMachineLib.rec_of_lt]
  have hBeven : ∀ k, A047355.P9536349142779926897.a (2 * k) = 7 * k := by
    intro k
    induction k with
    | zero => simp [hB0]
    | succ k ih =>
      have heq : 2 * (k + 1) = 2 * k + 2 := by ring
      rw [heq, hBstep, ih]
      ring
  have hBodd : ∀ k, A047355.P9536349142779926897.a (2 * k + 1) = 3 + 7 * k := by
    intro k
    induction k with
    | zero => simp [hB1]
    | succ k ih =>
      have heq : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by ring
      rw [heq, hBstep, ih]
      ring
  have hCstep : ∀ n, P15799004001134296057.a (n + 5) =
      P15799004001134296057.a n + 7 := by
    intro n
    have hlt : n < n + 5 := by omega
    have hsub : n + 5 - 5 = n := by omega
    have h := SequenceMachineLib.rec_of_le ([0, 2, 3, 5, 6] : List ℕ)
      (fun n a => a (n - 5) + 7) (n := n + 5) (by
        have hlen : ([0, 2, 3, 5, 6] : List ℕ).length = 5 := rfl
        omega)
    simpa [P15799004001134296057.a, hlt, hsub] using h
  have hC0 : P15799004001134296057.a 0 = 0 := by
    simp [P15799004001134296057.a, SequenceMachineLib.rec_of_lt]
  have hC1 : P15799004001134296057.a 1 = 2 := by
    simp [P15799004001134296057.a, SequenceMachineLib.rec_of_lt]
  have hC2 : P15799004001134296057.a 2 = 3 := by
    simp [P15799004001134296057.a, SequenceMachineLib.rec_of_lt]
  have hC3 : P15799004001134296057.a 3 = 5 := by
    simp [P15799004001134296057.a, SequenceMachineLib.rec_of_lt]
  have hC4 : P15799004001134296057.a 4 = 6 := by
    simp [P15799004001134296057.a, SequenceMachineLib.rec_of_lt]
  have hCform : ∀ k r, P15799004001134296057.a (5 * k + r) =
      7 * k + P15799004001134296057.a r := by
    intro k r
    induction k with
    | zero => simp
    | succ k ih =>
      have heq : 5 * (k + 1) + r = (5 * k + r) + 5 := by ring
      rw [heq, hCstep, ih]
      ring
  have hqC : ∀ n, (P15799004001134296057.a n) % 7 ≠ 1 ∧
      (P15799004001134296057.a n) % 7 ≠ 4 := by
    intro n
    have hcases : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by
      omega
    have hform : P15799004001134296057.a n =
        7 * (n / 5) + P15799004001134296057.a (n % 5) := by
      have h := hCform (n / 5) (n % 5)
      rwa [show 5 * (n / 5) + n % 5 = n by omega] at h
    rw [hform]
    rcases hcases with h | h | h | h | h <;> rw [h] <;>
      simp only [hC0, hC1, hC2, hC3, hC4] <;> refine ⟨?_, ?_⟩ <;> omega
  have hf1 : ∀ j, P5514908943450644979.f1 j =
      (A047355.P9536349142779926897.a j : ℤ) + 1 := by
    intro j
    simp [P5514908943450644979.f1, A047355]
  have hp_iff : ∀ x : ℕ, (∀ j, P5514908943450644979.f1 j ≠ (x : ℤ)) ↔
      (x % 7 ≠ 1 ∧ x % 7 ≠ 4) := by
    intro x
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · intro hxmod
        have key : P5514908943450644979.f1 (2 * (x / 7)) = (x : ℤ) := by
          rw [hf1, hBeven]
          have hnat : 7 * (x / 7) + 1 = x := by omega
          exact_mod_cast hnat
        exact h _ key
      · intro hxmod
        have key : P5514908943450644979.f1 (2 * (x / 7) + 1) = (x : ℤ) := by
          rw [hf1, hBodd]
          have hnat : 3 + 7 * (x / 7) + 1 = x := by omega
          exact_mod_cast hnat
        exact h _ key
    · intro hx j hj
      rw [hf1] at hj
      have hpar : j % 2 = 0 ∨ j % 2 = 1 := by omega
      rcases hpar with hpar | hpar
      · have hj_eq : j = 2 * (j / 2) := by omega
        rw [hj_eq, hBeven] at hj
        have hnat : 7 * (j / 2) + 1 = x := by exact_mod_cast hj
        apply hx.1
        omega
      · have hj_eq : j = 2 * (j / 2) + 1 := by omega
        rw [hj_eq, hBodd] at hj
        have hnat : 3 + 7 * (j / 2) + 1 = x := by exact_mod_cast hj
        apply hx.2
        omega
  have hcount_eq : ∀ m, Nat.count (fun x : ℕ => ∀ j,
        P5514908943450644979.f1 j ≠ (x : ℤ)) m =
      Nat.count (fun x : ℕ => x % 7 ≠ 1 ∧ x % 7 ≠ 4) m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, Nat.count_succ, ih]
      simp [hp_iff m]
  have hQ7 : ∀ m, Nat.count (fun x : ℕ => x % 7 ≠ 1 ∧ x % 7 ≠ 4) (m + 7) =
      Nat.count (fun x : ℕ => x % 7 ≠ 1 ∧ x % 7 ≠ 4) m + 5 := by
    intro m
    have hm : m % 7 = 0 ∨ m % 7 = 1 ∨ m % 7 = 2 ∨ m % 7 = 3 ∨
        m % 7 = 4 ∨ m % 7 = 5 ∨ m % 7 = 6 := by omega
    have e76 : m + 7 = m + 6 + 1 := by ring
    have e65 : m + 6 = m + 5 + 1 := by ring
    have e54 : m + 5 = m + 4 + 1 := by ring
    have e43 : m + 4 = m + 3 + 1 := by ring
    have e32 : m + 3 = m + 2 + 1 := by ring
    have e21 : m + 2 = m + 1 + 1 := by ring
    rcases hm with hm | hm | hm | hm | hm | hm | hm <;>
      simp [e76, e65, e54, e43, e32, e21, Nat.count_succ, Nat.add_mod, hm] <;> omega
  have hQbase : ∀ r, r < 5 → Nat.count (fun x : ℕ => x % 7 ≠ 1 ∧ x % 7 ≠ 4)
      (P15799004001134296057.a r) = r := by
    intro r hr
    interval_cases r <;> simp only [hC0, hC1, hC2, hC3, hC4] <;> decide
  have hQcount_form : ∀ k r, r < 5 → Nat.count
      (fun x : ℕ => x % 7 ≠ 1 ∧ x % 7 ≠ 4)
      (P15799004001134296057.a (5 * k + r)) = 5 * k + r := by
    intro k r hr
    induction k with
    | zero => simpa using hQbase r hr
    | succ k ih =>
      have hCeq : P15799004001134296057.a (5 * (k + 1) + r) =
          P15799004001134296057.a (5 * k + r) + 7 := by
        rw [hCform (k + 1) r, hCform k r]
        ring
      rw [hCeq, hQ7, ih]
      ring
  have hcountC : ∀ n, Nat.count (fun x : ℕ => ∀ j,
        P5514908943450644979.f1 j ≠ (x : ℤ))
      (P15799004001134296057.a n) = n := by
    intro n
    rw [hcount_eq]
    have h := hQcount_form (n / 5) (n % 5) (by omega)
    rwa [show 5 * (n / 5) + n % 5 = n by omega] at h
  intro n
  have hnth : Nat.nth (fun x : ℕ => ∀ j,
        P5514908943450644979.f1 j ≠ (x : ℤ))
      (Nat.count (fun x : ℕ => ∀ j,
        P5514908943450644979.f1 j ≠ (x : ℤ))
        (P15799004001134296057.a n)) =
      P15799004001134296057.a n :=
    Nat.nth_count ((hp_iff (P15799004001134296057.a n)).mpr (hqC n))
  rw [hcountC n] at hnth
  have h1 : P5514908943450644979.a n = P15799004001134296057.a n := hnth
  simp [h1, A047332]
