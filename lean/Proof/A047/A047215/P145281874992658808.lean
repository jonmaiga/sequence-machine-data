import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `record[n-(2*n)%5]` -/
theorem A047215.P145281874992658808.correct : A047215.P145281874992658808.Spec := by
  intro n
  have hf0 : ∀ k : ℕ, P145281874992658808.f1 (5 * k) = 5 * (k : ℤ) := by
    intro k
    have hmod : 2 * (5 * k) % 5 = 0 := by omega
    simp only [P145281874992658808.f1, SequenceMachineLib.memo_apply, hmod]
    push_cast
    ring
  have hf1 : ∀ k : ℕ, P145281874992658808.f1 (5 * k + 1) = 5 * (k : ℤ) - 1 := by
    intro k
    have hmod : 2 * (5 * k + 1) % 5 = 2 := by omega
    simp only [P145281874992658808.f1, SequenceMachineLib.memo_apply, hmod]
    push_cast
    ring
  have hf2 : ∀ k : ℕ, P145281874992658808.f1 (5 * k + 2) = 5 * (k : ℤ) - 2 := by
    intro k
    have hmod : 2 * (5 * k + 2) % 5 = 4 := by omega
    simp only [P145281874992658808.f1, SequenceMachineLib.memo_apply, hmod]
    push_cast
    ring
  have hf3 : ∀ k : ℕ, P145281874992658808.f1 (5 * k + 3) = 5 * (k : ℤ) + 2 := by
    intro k
    have hmod : 2 * (5 * k + 3) % 5 = 1 := by omega
    simp only [P145281874992658808.f1, SequenceMachineLib.memo_apply, hmod]
    push_cast
    ring
  have hf4 : ∀ k : ℕ, P145281874992658808.f1 (5 * k + 4) = 5 * (k : ℤ) + 1 := by
    intro k
    have hmod : 2 * (5 * k + 4) % 5 = 3 := by omega
    simp only [P145281874992658808.f1, SequenceMachineLib.memo_apply, hmod]
    push_cast
    ring
  have hle : ∀ l : ℕ, P145281874992658808.f1 l ≤ (l : ℤ) := by
    intro l
    simp only [P145281874992658808.f1, SequenceMachineLib.memo_apply]
    have hnn : (0 : ℤ) ≤ ((2 * l % 5 : ℕ) : ℤ) := by
      exact_mod_cast Nat.zero_le (2 * l % 5)
    omega
  have hP : ∀ j : ℕ, (∀ l < j, P145281874992658808.f1 l < P145281874992658808.f1 j) ↔
      (j % 5 = 0 ∨ j % 5 = 3) := by
    intro j
    obtain ⟨k, r, hr, hj⟩ : ∃ k r : ℕ, r < 5 ∧ j = 5 * k + r :=
      ⟨j / 5, j % 5, Nat.mod_lt _ (by norm_num), by omega⟩
    subst hj
    interval_cases r
    · simp only [add_zero]
      constructor
      · intro _
        left
        omega
      · intro _ l hl
        rw [hf0 k]
        have h := hle l
        omega
    · constructor
      · intro hrec
        exfalso
        have hlt := hrec (5 * k) (by omega)
        rw [hf0 k, hf1 k] at hlt
        omega
      · intro hR
        exfalso
        rcases hR with h | h <;> omega
    · constructor
      · intro hrec
        exfalso
        have hlt := hrec (5 * k) (by omega)
        rw [hf0 k, hf2 k] at hlt
        omega
      · intro hR
        exfalso
        rcases hR with h | h <;> omega
    · constructor
      · intro _
        right
        omega
      · intro _ l hl
        by_cases hl2 : l < 5 * k + 2
        · rw [hf3 k]
          have h := hle l
          omega
        · have hleq : l = 5 * k + 2 := by omega
          subst hleq
          rw [hf2 k, hf3 k]
          omega
    · constructor
      · intro hrec
        exfalso
        have hlt := hrec (5 * k + 3) (by omega)
        rw [hf3 k, hf4 k] at hlt
        omega
      · intro hR
        exfalso
        rcases hR with h | h <;> omega
  have hcount5 : ∀ m : ℕ,
      Nat.count (fun j : ℕ => j % 5 = 0 ∨ j % 5 = 3) (5 * m) = 2 * m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hp0 : (5 * m) % 5 = 0 ∨ (5 * m) % 5 = 3 := by
        left
        omega
      have hp1 : ¬ ((5 * m + 1) % 5 = 0 ∨ (5 * m + 1) % 5 = 3) := by omega
      have hp2 : ¬ ((5 * m + 2) % 5 = 0 ∨ (5 * m + 2) % 5 = 3) := by omega
      have hp3 : (5 * m + 3) % 5 = 0 ∨ (5 * m + 3) % 5 = 3 := by
        right
        omega
      have hp4 : ¬ ((5 * m + 4) % 5 = 0 ∨ (5 * m + 4) % 5 = 3) := by omega
      have hblock : Nat.count (fun j : ℕ => j % 5 = 0 ∨ j % 5 = 3) (5 * m + 5) =
          Nat.count (fun j : ℕ => j % 5 = 0 ∨ j % 5 = 3) (5 * m) + 2 := by
        have e5 : 5 * m + 5 = (5 * m + 4) + 1 := by ring
        have e4 : 5 * m + 4 = (5 * m + 3) + 1 := by ring
        have e3 : 5 * m + 3 = (5 * m + 2) + 1 := by ring
        have e2 : 5 * m + 2 = (5 * m + 1) + 1 := by ring
        have e1 : 5 * m + 1 = (5 * m) + 1 := by ring
        simp only [e5, e4, e3, e2, e1, Nat.count_succ, hp0, hp1, hp2, hp3, hp4,
          ite_true, ite_false, add_zero]
      have hstep : 5 * (m + 1) = 5 * m + 5 := by ring
      rw [hstep, hblock, ih]
      omega
  have hcount3 : ∀ m : ℕ,
      Nat.count (fun j : ℕ => j % 5 = 0 ∨ j % 5 = 3) (5 * m + 3) = 2 * m + 1 := by
    intro m
    have hp0 : (5 * m) % 5 = 0 ∨ (5 * m) % 5 = 3 := by
      left
      omega
    have hp1 : ¬ ((5 * m + 1) % 5 = 0 ∨ (5 * m + 1) % 5 = 3) := by omega
    have hp2 : ¬ ((5 * m + 2) % 5 = 0 ∨ (5 * m + 2) % 5 = 3) := by omega
    have e3 : 5 * m + 3 = (5 * m + 2) + 1 := by ring
    have e2 : 5 * m + 2 = (5 * m + 1) + 1 := by ring
    have e1 : 5 * m + 1 = (5 * m) + 1 := by ring
    have h5 := hcount5 m
    simp only [e3, e2, e1, Nat.count_succ, hp0, hp1, hp2, ite_true, ite_false, add_zero]
    omega
  have hnth0 : ∀ m : ℕ, Nat.nth (fun j : ℕ => j % 5 = 0 ∨ j % 5 = 3) (2 * m) = 5 * m := by
    intro m
    have hQ : (5 * m) % 5 = 0 ∨ (5 * m) % 5 = 3 := by
      left
      omega
    have h : Nat.nth (fun j : ℕ => j % 5 = 0 ∨ j % 5 = 3)
        (Nat.count (fun j : ℕ => j % 5 = 0 ∨ j % 5 = 3) (5 * m)) = 5 * m :=
      Nat.nth_count hQ
    rw [hcount5 m] at h
    exact h
  have hnth1 : ∀ m : ℕ,
      Nat.nth (fun j : ℕ => j % 5 = 0 ∨ j % 5 = 3) (2 * m + 1) = 5 * m + 3 := by
    intro m
    have hQ : (5 * m + 3) % 5 = 0 ∨ (5 * m + 3) % 5 = 3 := by
      right
      omega
    have h : Nat.nth (fun j : ℕ => j % 5 = 0 ∨ j % 5 = 3)
        (Nat.count (fun j : ℕ => j % 5 = 0 ∨ j % 5 = 3) (5 * m + 3)) = 5 * m + 3 :=
      Nat.nth_count hQ
    rw [hcount3 m] at h
    exact h
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hn : n = 2 * m := by omega
    subst hn
    have hnth_pred : Nat.nth
        (fun j => ∀ l < j, P145281874992658808.f1 l < P145281874992658808.f1 j)
        (2 * m) = 5 * m := by
      simp only [hP]
      exact hnth0 m
    simp only [P145281874992658808.a, SequenceMachineLib.memo_apply, A047215,
      P13086733239284223739.a, SequenceMachineLib.memo_apply]
    rw [SequenceMachineLib.nth_eq, hnth_pred, hf0 m]
    symm
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  · have hn : n = 2 * m + 1 := by omega
    subst hn
    have hnth_pred : Nat.nth
        (fun j => ∀ l < j, P145281874992658808.f1 l < P145281874992658808.f1 j)
        (2 * m + 1) = 5 * m + 3 := by
      simp only [hP]
      exact hnth1 m
    simp only [P145281874992658808.a, SequenceMachineLib.memo_apply, A047215,
      P13086733239284223739.a, SequenceMachineLib.memo_apply]
    rw [SequenceMachineLib.nth_eq, hnth_pred, hf3 m]
    symm
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
