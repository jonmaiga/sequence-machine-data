import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[(a((n+1)%2)+5)/2]` with `a(0)=1` -/
theorem A047346.P11783752605147536507.correct : A047346.P11783752605147536507.Spec := by
  intro n
  have hf : ∀ m, P11783752605147536507.f1 m = if m = 0 then (1 : ℚ) else if m % 2 = 1 then 3 else 4 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases hm0 : m = 0
      · subst hm0
        have h0 := SequenceMachineLib.rec_of_lt ([1] : List ℚ) (fun n f1 => (f1 ((n + 1) % 2) + 5) / 2) (show 0 < ([1] : List ℚ).length by simp)
        simpa [P11783752605147536507.f1] using h0
      · have hm1 : 1 ≤ m := by omega
        have hlt : (m + 1) % 2 < m := by omega
        have hrec : P11783752605147536507.f1 m = (P11783752605147536507.f1 ((m + 1) % 2) + 5) / 2 := by
          have h := SequenceMachineLib.rec_of_le ([1] : List ℚ) (fun n f1 => (f1 ((n + 1) % 2) + 5) / 2) (show ([1] : List ℚ).length ≤ m by simpa using hm1)
          simp [hlt] at h
          exact h
        rw [hrec, ih ((m + 1) % 2) hlt]
        have hpar : m % 2 = 0 ∨ m % 2 = 1 := by omega
        rcases hpar with hm | hm
        · have h1 : (m + 1) % 2 = 1 := by omega
          norm_num [h1, hm0, hm]
        · have h1 : (m + 1) % 2 = 0 := by omega
          norm_num [h1, hm0, hm]
  have key : ∀ k, (∑ j ∈ Finset.range (2 * k + 1), P11783752605147536507.f1 j = 7 * (k : ℚ) + 1) ∧ (∑ j ∈ Finset.range (2 * k + 2), P11783752605147536507.f1 j = 7 * (k : ℚ) + 4) := by
    intro k
    induction k with
    | zero =>
      constructor <;> norm_num [Finset.sum_range_succ, hf]
    | succ k ih =>
      obtain ⟨_, ih2⟩ := ih
      have hval_even : P11783752605147536507.f1 (2 * k + 2) = 4 := by
        have hm : (2 * k + 2) % 2 = 0 := by omega
        have hm0 : 2 * k + 2 ≠ 0 := by omega
        rw [hf]
        norm_num [hm, hm0]
      have hval_odd : P11783752605147536507.f1 (2 * k + 3) = 3 := by
        have hm : (2 * k + 3) % 2 = 1 := by omega
        have hm0 : 2 * k + 3 ≠ 0 := by omega
        rw [hf]
        norm_num [hm, hm0]
      have hmid : ∑ j ∈ Finset.range (2 * k + 3), P11783752605147536507.f1 j = 7 * (k : ℚ) + 8 := by
        have e : 2 * k + 3 = (2 * k + 2) + 1 := by ring
        rw [e, Finset.sum_range_succ, ih2, hval_even]
        ring
      constructor
      · have e : 2 * (k + 1) + 1 = 2 * k + 3 := by ring
        rw [e, hmid]
        push_cast
        ring
      · have e : 2 * (k + 1) + 2 = (2 * k + 3) + 1 := by ring
        rw [e, Finset.sum_range_succ, hmid, hval_odd]
        push_cast
        ring
  have hpar : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases hpar with hn | hn
  · obtain ⟨k, hk⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
    subst hk
    simp only [P11783752605147536507.a, A047346, P15338646507102872476.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
    rw [(key k).1]
    have hcast : (7 * (k : ℚ) + 1) = ((7 * (k : ℤ) + 1 : ℤ) : ℚ) := by
      push_cast
      ring
    rw [hcast, Int.cast_inj]
    symm
    rw [Int.floor_eq_iff]
    constructor <;> push_cast <;> linarith
  · obtain ⟨k, hk⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
    subst hk
    simp only [P11783752605147536507.a, A047346, P15338646507102872476.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
    have er : 2 * k + 1 + 1 = 2 * k + 2 := by ring
    rw [er, (key k).2]
    have hcast : (7 * (k : ℚ) + 4) = ((7 * (k : ℤ) + 4 : ℤ) : ℚ) := by
      push_cast
      ring
    rw [hcast, Int.cast_inj]
    symm
    rw [Int.floor_eq_iff]
    constructor <;> push_cast <;> linarith
