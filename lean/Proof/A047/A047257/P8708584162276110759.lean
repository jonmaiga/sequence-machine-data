import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `lt[n+3, n%6+n]` -/
theorem A047257.P8708584162276110759.correct : A047257.P8708584162276110759.Spec := by
  intro n
  have hp4 : ∀ k : ℕ, 6 * k + 4 + 3 < (6 * k + 4) % 6 + (6 * k + 4) := by
    intro k
    have hm : (6 * k + 4) % 6 = 4 := by omega
    omega
  have hp5 : ∀ k : ℕ, 6 * k + 5 + 3 < (6 * k + 5) % 6 + (6 * k + 5) := by
    intro k
    have hm : (6 * k + 5) % 6 = 5 := by omega
    omega
  have hinfinite : {j | j + 3 < j % 6 + j}.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro a
    refine ⟨6 * a + 4, ?_, ?_⟩
    · have hm : (6 * a + 4) % 6 = 4 := by omega
      first | (show 6 * a + 4 + 3 < (6 * a + 4) % 6 + (6 * a + 4); omega) | omega
    · have hm : (6 * a + 4) % 6 = 4 := by omega
      first | omega | (show 6 * a + 4 + 3 < (6 * a + 4) % 6 + (6 * a + 4); omega)
  have csucc : ∀ m : ℕ, Nat.count (fun j => j + 3 < j % 6 + j) (m + 1) =
      Nat.count (fun j => j + 3 < j % 6 + j) m + (if m + 3 < m % 6 + m then 1 else 0) := by
    intro m
    first | exact Nat.count_succ m | (by_cases h : m + 3 < m % 6 + m <;> simp [Nat.count_succ, h]) | simp [Nat.count_succ]
  have count4 : ∀ k : ℕ, Nat.count (fun j => j + 3 < j % 6 + j) (6 * k + 4) = 2 * k := by
    intro k
    induction k with
    | zero => first | decide | simp [csucc]
    | succ k ih =>
      have h0 : 6 * k + 4 + 3 < (6 * k + 4) % 6 + (6 * k + 4) := hp4 k
      have h1 : 6 * k + 4 + 1 + 3 < (6 * k + 4 + 1) % 6 + (6 * k + 4 + 1) := by
        have hm : (6 * k + 4 + 1) % 6 = 5 := by omega
        omega
      have h2 : ¬ (6 * k + 4 + 1 + 1 + 3 < (6 * k + 4 + 1 + 1) % 6 + (6 * k + 4 + 1 + 1)) := by
        have hm : (6 * k + 4 + 1 + 1) % 6 = 0 := by omega
        omega
      have h3 : ¬ (6 * k + 4 + 1 + 1 + 1 + 3 < (6 * k + 4 + 1 + 1 + 1) % 6 + (6 * k + 4 + 1 + 1 + 1)) := by
        have hm : (6 * k + 4 + 1 + 1 + 1) % 6 = 1 := by omega
        omega
      have h4 : ¬ (6 * k + 4 + 1 + 1 + 1 + 1 + 3 < (6 * k + 4 + 1 + 1 + 1 + 1) % 6 + (6 * k + 4 + 1 + 1 + 1 + 1)) := by
        have hm : (6 * k + 4 + 1 + 1 + 1 + 1) % 6 = 2 := by omega
        omega
      have h5 : ¬ (6 * k + 4 + 1 + 1 + 1 + 1 + 1 + 3 < (6 * k + 4 + 1 + 1 + 1 + 1 + 1) % 6 + (6 * k + 4 + 1 + 1 + 1 + 1 + 1)) := by
        have hm : (6 * k + 4 + 1 + 1 + 1 + 1 + 1) % 6 = 3 := by omega
        omega
      have e : 6 * (k + 1) + 4 = (6 * k + 4) + 6 := by ring
      rw [e]
      show Nat.count (fun j => j + 3 < j % 6 + j) (6 * k + 4 + 1 + 1 + 1 + 1 + 1 + 1) = 2 * (k + 1)
      rw [csucc, csucc, csucc, csucc, csucc, csucc]
      rw [if_pos h0, if_pos h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, ih]
      ring
  have count5 : ∀ k : ℕ, Nat.count (fun j => j + 3 < j % 6 + j) (6 * k + 5) = 2 * k + 1 := by
    intro k
    have e : 6 * k + 5 = (6 * k + 4) + 1 := by ring
    rw [e, csucc, if_pos (hp4 k), count4 k]
  have hpar : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases hpar with hpar | hpar
  · obtain ⟨k, hk⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
    have hnth : Nat.nth (fun j => j + 3 < j % 6 + j) n = 6 * k + 4 := by
      have h1 : Nat.nth (fun j => j + 3 < j % 6 + j) (Nat.count (fun j => j + 3 < j % 6 + j) (6 * k + 4)) = 6 * k + 4 := by
        first | exact Nat.nth_count_of_infinite hinfinite (hp4 k) | exact Nat.nth_count (hp4 k) | exact Nat.nth_count_of_infinite (hp4 k) hinfinite
      rw [count4 k, ← hk] at h1
      exact h1
    have ha_val : P8708584162276110759.a n = 6 * k + 4 := by
      simp only [P8708584162276110759.a, P8708584162276110759.f1, P8708584162276110759.f2, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
      exact hnth
    rw [ha_val]
    simp only [A047257, A047257.P17360872395196729872.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
    have hpow : (-1 : ℤ) ^ (n + 1) = -1 := by
      have e : n + 1 = 2 * k + 1 := by omega
      rw [e, pow_succ, pow_mul]
      simp
    rw [hpow, hk]
    push_cast
    ring
  · obtain ⟨k, hk⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
    have hnth : Nat.nth (fun j => j + 3 < j % 6 + j) n = 6 * k + 5 := by
      have h1 : Nat.nth (fun j => j + 3 < j % 6 + j) (Nat.count (fun j => j + 3 < j % 6 + j) (6 * k + 5)) = 6 * k + 5 := by
        first | exact Nat.nth_count_of_infinite hinfinite (hp5 k) | exact Nat.nth_count (hp5 k) | exact Nat.nth_count_of_infinite (hp5 k) hinfinite
      rw [count5 k, ← hk] at h1
      exact h1
    have ha_val : P8708584162276110759.a n = 6 * k + 5 := by
      simp only [P8708584162276110759.a, P8708584162276110759.f1, P8708584162276110759.f2, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
      exact hnth
    rw [ha_val]
    simp only [A047257, A047257.P17360872395196729872.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
    have hpow : (-1 : ℤ) ^ (n + 1) = 1 := by
      have e : n + 1 = 2 * (k + 1) := by omega
      rw [e, pow_mul]
      simp
    rw [hpow, hk]
    push_cast
    ring
