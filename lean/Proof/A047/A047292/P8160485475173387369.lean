import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[floor(a(n-3))]` with `a(0)=2, a(1)=2, a(2)=2, a(3)=3` -/
theorem A047292.P8160485475173387369.correct : A047292.P8160485475173387369.Spec := by
  intro n
  have h_f0 : P8160485475173387369.f1 0 = 2 := by
    have hlen : (0 : ℕ) < ([2, 2, 2, 3] : List ℕ).length := by
      show (0 : ℕ) < 4
      omega
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [2, 2, 2, 3]
      (fun n f1 => f1 (n - 3)) (n := 0) hlen
    simpa [P8160485475173387369.f1] using h
  have h_f1 : P8160485475173387369.f1 1 = 2 := by
    have hlen : (1 : ℕ) < ([2, 2, 2, 3] : List ℕ).length := by
      show (1 : ℕ) < 4
      omega
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [2, 2, 2, 3]
      (fun n f1 => f1 (n - 3)) (n := 1) hlen
    simpa [P8160485475173387369.f1] using h
  have h_f2 : P8160485475173387369.f1 2 = 2 := by
    have hlen : (2 : ℕ) < ([2, 2, 2, 3] : List ℕ).length := by
      show (2 : ℕ) < 4
      omega
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [2, 2, 2, 3]
      (fun n f1 => f1 (n - 3)) (n := 2) hlen
    simpa [P8160485475173387369.f1] using h
  have h_f3 : P8160485475173387369.f1 3 = 3 := by
    have hlen : (3 : ℕ) < ([2, 2, 2, 3] : List ℕ).length := by
      show (3 : ℕ) < 4
      omega
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [2, 2, 2, 3]
      (fun n f1 => f1 (n - 3)) (n := 3) hlen
    simpa [P8160485475173387369.f1] using h
  have hf : ∀ k : ℕ, P8160485475173387369.f1 k =
      if k % 3 = 0 ∧ k ≠ 0 then 3 else 2 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 4
      · interval_cases k <;> simp [h_f0, h_f1, h_f2, h_f3]
      · have hk4 : 4 ≤ k := by omega
        have hlen : ([2, 2, 2, 3] : List ℕ).length ≤ k := by
          show 4 ≤ k
          omega
        have hlt : k - 3 < k := by omega
        have hrec : P8160485475173387369.f1 k =
            P8160485475173387369.f1 (k - 3) := by
          have h := SequenceMachineLib.rec_of_le (α := ℕ) [2, 2, 2, 3]
            (fun n f1 => f1 (n - 3)) (n := k) hlen
          simpa [P8160485475173387369.f1, hlt] using h
        rw [hrec, ih (k - 3) hlt]
        by_cases hc : k % 3 = 0
        · have e1 : (k - 3) % 3 = 0 ∧ k - 3 ≠ 0 := ⟨by omega, by omega⟩
          have e2 : k % 3 = 0 ∧ k ≠ 0 := ⟨hc, by omega⟩
          rw [if_pos e1, if_pos e2]
        · have e1 : ¬ ((k - 3) % 3 = 0 ∧ k - 3 ≠ 0) := by omega
          have e2 : ¬ (k % 3 = 0 ∧ k ≠ 0) := by omega
          rw [if_neg e1, if_neg e2]
  have hs : ∀ n : ℕ, ∑ j ∈ Finset.range (n + 1), P8160485475173387369.f1 j =
      2 * (n + 1) + n / 3 := by
    intro n
    induction n with
    | zero =>
      simp [hf 0]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, hf (k + 1)]
      by_cases hc : (k + 1) % 3 = 0
      · have e : (k + 1) % 3 = 0 ∧ k + 1 ≠ 0 := ⟨hc, by omega⟩
        rw [if_pos e]
        have hdiv : (k + 1) / 3 = k / 3 + 1 := by omega
        rw [hdiv]
        omega
      · have e : ¬ ((k + 1) % 3 = 0 ∧ k + 1 ≠ 0) := by omega
        rw [if_neg e]
        have hdiv : (k + 1) / 3 = k / 3 := by omega
        rw [hdiv]
        omega
  have ha : (P8160485475173387369.a n : ℤ) =
      ((2 * (n + 1) + n / 3 : ℕ) : ℤ) := by
    have h1 : P8160485475173387369.a n = 2 * (n + 1) + n / 3 := by
      simp only [P8160485475173387369.a, SequenceMachineLib.memo_apply]
      exact hs n
    rw [h1]
  rw [ha]
  simp only [A047292, A047292.P3975331011880897353.a,
    SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  obtain ⟨k, hk⟩ : ∃ k, n = 3 * k ∨ n = 3 * k + 1 ∨ n = 3 * k + 2 := by
    refine ⟨n / 3, ?_⟩
    omega
  rcases hk with hk | hk | hk
  · subst hk
    have hdiv : (3 * k) / 3 = k := by omega
    rw [hdiv]
    symm
    rw [Int.floor_eq_iff]
    constructor <;> push_cast <;> linarith
  · subst hk
    have hdiv : (3 * k + 1) / 3 = k := by omega
    rw [hdiv]
    symm
    rw [Int.floor_eq_iff]
    constructor <;> push_cast <;> linarith
  · subst hk
    have hdiv : (3 * k + 2) / 3 = k := by omega
    rw [hdiv]
    symm
    rw [Int.floor_eq_iff]
    constructor <;> push_cast <;> linarith
