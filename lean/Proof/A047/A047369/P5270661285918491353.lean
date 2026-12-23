import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[floor(a(n-5))]` with `a(0)=1, a(1)=1, a(2)=1, a(3)=1, a(4)=1, a(5)=3` -/
theorem A047369.P5270661285918491353.correct : A047369.P5270661285918491353.Spec := by
  intro n
  have hf : ∀ k : ℕ, P5270661285918491353.f1 k =
      if k % 5 = 0 ∧ k ≠ 0 then 3 else 1 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 6
      · have hlen : k < ([1, 1, 1, 1, 1, 3] : List ℕ).length := by
          show k < 6
          omega
        have h := SequenceMachineLib.rec_of_lt (α := ℕ) [1, 1, 1, 1, 1, 3]
          (fun n f1 => f1 (n - 5)) (n := k) hlen
        interval_cases k <;> simpa [P5270661285918491353.f1] using h
      · have hlenle : ([1, 1, 1, 1, 1, 3] : List ℕ).length ≤ k := by
          show 6 ≤ k
          omega
        have hlt : k - 5 < k := by omega
        have hfkeq : P5270661285918491353.f1 k =
            P5270661285918491353.f1 (k - 5) := by
          have h := SequenceMachineLib.rec_of_le (α := ℕ) [1, 1, 1, 1, 1, 3]
            (fun n f1 => f1 (n - 5)) (n := k) hlenle
          simpa [P5270661285918491353.f1, hlt] using h
        rw [hfkeq, ih (k - 5) (by omega)]
        have hne1 : k ≠ 0 := by omega
        have hne2 : k - 5 ≠ 0 := by omega
        by_cases hmod : k % 5 = 0
        · have hmod2 : (k - 5) % 5 = 0 := by omega
          simp [hmod, hne1, hmod2, hne2]
        · have hmod2 : (k - 5) % 5 ≠ 0 := by omega
          simp [hmod, hmod2]
  have hsum : ∀ m : ℕ, ∑ j ∈ Finset.range (m + 1), P5270661285918491353.f1 j =
      (m + 1) + 2 * (m / 5) := by
    intro m
    induction m with
    | zero =>
      simp [hf 0]
    | succ k ih =>
      show (∑ j ∈ Finset.range (k + 1 + 1), P5270661285918491353.f1 j) =
        (k + 1 + 1) + 2 * ((k + 1) / 5)
      rw [Finset.sum_range_succ, ih, hf (k + 1)]
      by_cases hmod : (k + 1) % 5 = 0
      · have hne : k + 1 ≠ 0 := by omega
        rw [if_pos ⟨hmod, hne⟩]
        omega
      · have hnot : ¬ ((k + 1) % 5 = 0 ∧ k + 1 ≠ 0) := by
          intro h
          exact hmod h.1
        rw [if_neg hnot]
        omega
  have hfloor : ∀ m : ℕ, ⌊(m : ℚ) / 5⌋ = ((m / 5 : ℕ) : ℤ) := by
    intro m
    have hN : m = 5 * (m / 5) + m % 5 := by omega
    have hmod5 : ((m % 5 : ℕ) : ℚ) < 5 := by
      have h : m % 5 < 5 := by omega
      exact_mod_cast h
    have hmod0 : (0 : ℚ) ≤ ((m % 5 : ℕ) : ℚ) := Nat.cast_nonneg _
    have hQ : (m : ℚ) = 5 * ((m / 5 : ℕ) : ℚ) + ((m % 5 : ℕ) : ℚ) := by
      exact_mod_cast hN
    rw [Int.floor_eq_iff]
    simp only [Int.cast_natCast]
    constructor <;> linarith
  simp only [P5270661285918491353.a, A047369,
    A047369.P276909241574497612.a, SequenceMachineLib.memo_apply,
    Nat.add_sub_cancel]
  rw [hsum n, hfloor n]
  push_cast
  ring
