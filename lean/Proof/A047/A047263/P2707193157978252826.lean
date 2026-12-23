import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `ogf((x+x^2+2x^3+x^4+x^5)/(1-x-x^5+x^6))` -/
theorem A047263.P2707193157978252826.correct : A047263.P2707193157978252826.Spec := by
  have hL0 : SequenceMachineLib.ogf [0, 1, 1, 2, 1, 1] [1, -1, 0, 0, 0, -1, 1] 0 = 0 := by
    simp [SequenceMachineLib.ogf_zero]
  have hL1 : SequenceMachineLib.ogf [0, 1, 1, 2, 1, 1] [1, -1, 0, 0, 0, -1, 1] 1 = 1 := by
    rw [SequenceMachineLib.ogf_apply, Finset.sum_range_one, hL0]
    show (1 : ℤ) - (-1 : ℤ) * 0 = 1
    norm_num
  have hL2 : SequenceMachineLib.ogf [0, 1, 1, 2, 1, 1] [1, -1, 0, 0, 0, -1, 1] 2 = 2 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hL0, hL1]
  have hL3 : SequenceMachineLib.ogf [0, 1, 1, 2, 1, 1] [1, -1, 0, 0, 0, -1, 1] 3 = 4 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hL0, hL1, hL2]
  have hL4 : SequenceMachineLib.ogf [0, 1, 1, 2, 1, 1] [1, -1, 0, 0, 0, -1, 1] 4 = 5 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hL0, hL1, hL2, hL3]
  have hL5 : SequenceMachineLib.ogf [0, 1, 1, 2, 1, 1] [1, -1, 0, 0, 0, -1, 1] 5 = 6 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hL0, hL1, hL2, hL3, hL4]
  have hLrec : ∀ n, 6 ≤ n → SequenceMachineLib.ogf [0, 1, 1, 2, 1, 1] [1, -1, 0, 0, 0, -1, 1] n = SequenceMachineLib.ogf [0, 1, 1, 2, 1, 1] [1, -1, 0, 0, 0, -1, 1] (n - 1) + SequenceMachineLib.ogf [0, 1, 1, 2, 1, 1] [1, -1, 0, 0, 0, -1, 1] (n - 5) - SequenceMachineLib.ogf [0, 1, 1, 2, 1, 1] [1, -1, 0, 0, 0, -1, 1] (n - 6) := by
    intro n hn
    have hlen1 : ([0, 1, 1, 2, 1, 1] : List ℤ).length ≤ n := by
      show 6 ≤ n
      omega
    have hlen2 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).length ≤ n + 1 := by
      show 7 ≤ n + 1
      omega
    have h := SequenceMachineLib.ogf_eq_lags [0, 1, 1, 2, 1, 1] [1, -1, 0, 0, 0, -1, 1] n hlen1 hlen2
    rw [h]
    simp [Finset.sum_range_succ] <;> ring
  have hb : ∀ k, A047263.P10177617567604490545.a (k + 6) = A047263.P10177617567604490545.a (k + 5) + A047263.P10177617567604490545.a (k + 1) - A047263.P10177617567604490545.a k := by
    intro k
    unfold A047263.P10177617567604490545.a
    simp only [SequenceMachineLib.memo_apply]
    have e1 : ⌊(((k + 6 : ℕ) : ℤ) - 3 : ℚ) / 5⌋ = ⌊(((k + 1 : ℕ) : ℤ) - 3 : ℚ) / 5⌋ + 1 := by
      have hr : (((k + 6 : ℕ) : ℤ) - 3 : ℚ) / 5 = (((k + 1 : ℕ) : ℤ) - 3 : ℚ) / 5 + 1 := by
        push_cast
        ring
      rw [hr]
      exact Int.floor_add_one _
    have e2 : ⌊(((k + 5 : ℕ) : ℤ) - 3 : ℚ) / 5⌋ = ⌊((k : ℤ) - 3 : ℚ) / 5⌋ + 1 := by
      have hr : (((k + 5 : ℕ) : ℤ) - 3 : ℚ) / 5 = ((k : ℤ) - 3 : ℚ) / 5 + 1 := by
        push_cast
        ring
      rw [hr]
      exact Int.floor_add_one _
    rw [e1, e2]
    push_cast
    ring
  have hMain : ∀ n, SequenceMachineLib.ogf [0, 1, 1, 2, 1, 1] [1, -1, 0, 0, 0, -1, 1] n = A047263 (n + 1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 6
      · interval_cases n
        · rw [hL0]
          unfold A047263 A047263.P10177617567604490545.a
          simp only [SequenceMachineLib.memo_apply]
          norm_num
        · rw [hL1]
          unfold A047263 A047263.P10177617567604490545.a
          simp only [SequenceMachineLib.memo_apply]
          norm_num
        · rw [hL2]
          unfold A047263 A047263.P10177617567604490545.a
          simp only [SequenceMachineLib.memo_apply]
          norm_num
        · rw [hL3]
          unfold A047263 A047263.P10177617567604490545.a
          simp only [SequenceMachineLib.memo_apply]
          norm_num
        · rw [hL4]
          unfold A047263 A047263.P10177617567604490545.a
          simp only [SequenceMachineLib.memo_apply]
          norm_num
        · rw [hL5]
          unfold A047263 A047263.P10177617567604490545.a
          simp only [SequenceMachineLib.memo_apply]
          norm_num
      · obtain ⟨k, rfl⟩ : ∃ k, n = k + 6 := ⟨n - 6, by omega⟩
        have hrec := hLrec (k + 6) (by omega)
        have s1 : k + 6 - 1 = k + 5 := by omega
        have s5 : k + 6 - 5 = k + 1 := by omega
        have s6 : k + 6 - 6 = k := by omega
        rw [s1, s5, s6] at hrec
        rw [hrec, ih (k + 5) (by omega), ih (k + 1) (by omega), ih k (by omega)]
        exact (hb k).symm
  show ∀ n, P2707193157978252826.a n = A047263 (n + 1)
  intro n
  exact hMain n
