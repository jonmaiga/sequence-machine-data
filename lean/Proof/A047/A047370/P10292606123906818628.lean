import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[2^abs((1-n)%3)]` -/
theorem A047370.P10292606123906818628.correct : A047370.P10292606123906818628.Spec := by
  have hB0 : P11008166849489389461.a 0 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 3, 5, 9] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by decide)
    exact h
  have hB1 : P11008166849489389461.a 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 3, 5, 9] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by decide)
    exact h
  have hB2 : P11008166849489389461.a 2 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 3, 5, 9] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by decide)
    exact h
  have hB3 : P11008166849489389461.a 3 = 9 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 3, 5, 9] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by decide)
    exact h
  have hBrec : ∀ m : ℕ, P11008166849489389461.a (m + 4) =
      P11008166849489389461.a (m + 3) + P11008166849489389461.a (m + 1) -
        P11008166849489389461.a m := by
    intro m
    have hlen : ([2, 3, 5, 9] : List ℤ).length ≤ m + 4 := by
      show 4 ≤ m + 4
      omega
    have h := SequenceMachineLib.rec_of_le ([2, 3, 5, 9] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) hlen
    have e1 : m + 4 - 1 = m + 3 := by omega
    have e2 : m + 4 - 3 = m + 1 := by omega
    have e3 : m + 4 - 4 = m := by omega
    have l1 : m + 3 < m + 4 := by omega
    have l2 : m + 1 < m + 4 := by omega
    have l3 : m < m + 4 := by omega
    simp [e1, e2, e3, l1, l2, l3] at h
    exact h
  have hS : ∀ k : ℕ, P10292606123906818628.a k =
      ∑ j ∈ Finset.range (k + 1), P10292606123906818628.f1 j := by
    intro k
    simp only [P10292606123906818628.a, SequenceMachineLib.memo_apply]
  have hS_succ : ∀ k : ℕ, P10292606123906818628.a (k + 1) =
      P10292606123906818628.a k + P10292606123906818628.f1 (k + 1) := by
    intro k
    rw [hS (k + 1), hS k, Finset.sum_range_succ]
  have hf_period : ∀ m : ℕ, P10292606123906818628.f1 (m + 4) =
      P10292606123906818628.f1 (m + 1) := by
    have key : ∀ k : ℕ, Int.tmod (-(k : ℤ)) 3 = -(((k % 3 : ℕ) : ℤ)) := by
      intro k
      cases k with
      | zero => rfl
      | succ k =>
        first
        | rfl
        | simp [Int.tmod]
        | (unfold Int.tmod; simp)
    intro m
    have ht : Int.tmod (1 - (((m + 4 : ℕ) : ℤ))) 3 =
        Int.tmod (1 - (((m + 1 : ℕ) : ℤ))) 3 := by
      have e1 : (1 - (((m + 4 : ℕ) : ℤ))) = -(((m + 3 : ℕ) : ℤ)) := by
        push_cast
        ring
      have e2 : (1 - (((m + 1 : ℕ) : ℤ))) = -((m : ℤ)) := by
        push_cast
        ring
      rw [e1, e2, key (m + 3), key m]
      have hm : (m + 3) % 3 = m % 3 := by omega
      rw [hm]
    simp only [P10292606123906818628.f1, SequenceMachineLib.memo_apply, ht]
  show ∀ n : ℕ, P10292606123906818628.a n =
    ((P11008166849489389461.a n : ℤ) : ℚ)
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < 4
    · interval_cases n <;>
        norm_num [hB0, hB1, hB2, hB3, P10292606123906818628.a,
          P10292606123906818628.f1, Finset.sum_range_succ]
    · have hn4 : 4 ≤ n := by omega
      obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 4 := ⟨n - 4, by omega⟩
      have ih1 := ih (m + 3) (by omega)
      have ih2 := ih (m + 1) (by omega)
      have ih3 := ih m (by omega)
      rw [hBrec m]
      push_cast
      rw [← ih1, ← ih2, ← ih3]
      have hs4 : P10292606123906818628.a (m + 4) =
          P10292606123906818628.a (m + 3) + P10292606123906818628.f1 (m + 4) :=
        hS_succ (m + 3)
      have hs1 : P10292606123906818628.a (m + 1) =
          P10292606123906818628.a m + P10292606123906818628.f1 (m + 1) :=
        hS_succ m
      rw [hs4, hs1, hf_period m]
      ring
