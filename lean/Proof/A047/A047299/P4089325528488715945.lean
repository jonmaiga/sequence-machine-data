import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[floor(a(n-5))]` with `a(0)=0, a(1)=1, a(2)=2, a(3)=1, a(4)=2, a(5)=1` -/
theorem A047299.P4089325528488715945.correct : A047299.P4089325528488715945.Spec := by
  unfold P4089325528488715945.Spec
  have hf0 : P4089325528488715945.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 1, 2, 1] : List ℕ) (fun n f1 => f1 (n - 5)) (show (0 : ℕ) < ([0, 1, 2, 1, 2, 1] : List ℕ).length by decide)
    exact h
  have hf1 : P4089325528488715945.f1 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 1, 2, 1] : List ℕ) (fun n f1 => f1 (n - 5)) (show (1 : ℕ) < ([0, 1, 2, 1, 2, 1] : List ℕ).length by decide)
    exact h
  have hf2 : P4089325528488715945.f1 2 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 1, 2, 1] : List ℕ) (fun n f1 => f1 (n - 5)) (show (2 : ℕ) < ([0, 1, 2, 1, 2, 1] : List ℕ).length by decide)
    exact h
  have hf3 : P4089325528488715945.f1 3 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 1, 2, 1] : List ℕ) (fun n f1 => f1 (n - 5)) (show (3 : ℕ) < ([0, 1, 2, 1, 2, 1] : List ℕ).length by decide)
    exact h
  have hf4 : P4089325528488715945.f1 4 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 1, 2, 1] : List ℕ) (fun n f1 => f1 (n - 5)) (show (4 : ℕ) < ([0, 1, 2, 1, 2, 1] : List ℕ).length by decide)
    exact h
  have hf5 : P4089325528488715945.f1 5 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 1, 2, 1] : List ℕ) (fun n f1 => f1 (n - 5)) (show (5 : ℕ) < ([0, 1, 2, 1, 2, 1] : List ℕ).length by decide)
    exact h
  have hformula : ∀ k : ℕ, 1 ≤ k → P4089325528488715945.f1 k = if k % 5 = 2 ∨ k % 5 = 4 then 2 else 1 := by
    intro k
    induction k using Nat.strong_induction_on
    rename_i k IH
    intro hk
    by_cases hk6 : k < 6
    · interval_cases k <;> simp [hf1, hf2, hf3, hf4, hf5]
    · have hk6' : 6 ≤ k := by omega
      have hstep : P4089325528488715945.f1 k = P4089325528488715945.f1 (k - 5) := by
        have h := SequenceMachineLib.rec_of_le ([0, 1, 2, 1, 2, 1] : List ℕ) (fun n f1 => f1 (n - 5)) (show ([0, 1, 2, 1, 2, 1] : List ℕ).length ≤ k by simpa using hk6')
        simp [show k - 5 < k by omega] at h
        exact h
      have hmod : k % 5 = (k - 5) % 5 := by omega
      rw [hstep, IH (k - 5) (by omega) (by omega), hmod]
  have hblock : ∀ m : ℕ, P4089325528488715945.f1 (m + 1) + P4089325528488715945.f1 (m + 2) + P4089325528488715945.f1 (m + 3) + P4089325528488715945.f1 (m + 4) + P4089325528488715945.f1 (m + 5) = 7 := by
    intro m
    rw [hformula (m + 1) (by omega), hformula (m + 2) (by omega), hformula (m + 3) (by omega), hformula (m + 4) (by omega), hformula (m + 5) (by omega)]
    have hcases : m % 5 = 0 ∨ m % 5 = 1 ∨ m % 5 = 2 ∨ m % 5 = 3 ∨ m % 5 = 4 := by
      have hlt := Nat.mod_lt m (show 0 < 5 by norm_num)
      omega
    rcases hcases with h | h | h | h | h
    · have a1 : (m + 1) % 5 = 1 := by omega
      have a2 : (m + 2) % 5 = 2 := by omega
      have a3 : (m + 3) % 5 = 3 := by omega
      have a4 : (m + 4) % 5 = 4 := by omega
      have a5 : (m + 5) % 5 = 0 := by omega
      simp [h, a1, a2, a3, a4, a5]
    · have a1 : (m + 1) % 5 = 2 := by omega
      have a2 : (m + 2) % 5 = 3 := by omega
      have a3 : (m + 3) % 5 = 4 := by omega
      have a4 : (m + 4) % 5 = 0 := by omega
      have a5 : (m + 5) % 5 = 1 := by omega
      simp [h, a1, a2, a3, a4, a5]
    · have a1 : (m + 1) % 5 = 3 := by omega
      have a2 : (m + 2) % 5 = 4 := by omega
      have a3 : (m + 3) % 5 = 0 := by omega
      have a4 : (m + 4) % 5 = 1 := by omega
      have a5 : (m + 5) % 5 = 2 := by omega
      simp [h, a1, a2, a3, a4, a5]
    · have a1 : (m + 1) % 5 = 4 := by omega
      have a2 : (m + 2) % 5 = 0 := by omega
      have a3 : (m + 3) % 5 = 1 := by omega
      have a4 : (m + 4) % 5 = 2 := by omega
      have a5 : (m + 5) % 5 = 3 := by omega
      simp [h, a1, a2, a3, a4, a5]
    · have a1 : (m + 1) % 5 = 0 := by omega
      have a2 : (m + 2) % 5 = 1 := by omega
      have a3 : (m + 3) % 5 = 2 := by omega
      have a4 : (m + 4) % 5 = 3 := by omega
      have a5 : (m + 5) % 5 = 4 := by omega
      simp [h, a1, a2, a3, a4, a5]
  have ha_step : ∀ m : ℕ, P4089325528488715945.a (m + 5) = P4089325528488715945.a m + 7 := by
    intro m
    have hb := hblock m
    unfold P4089325528488715945.a
    simp only [SequenceMachineLib.memo_apply, Finset.sum_range_succ]
    omega
  have hrhs_step : ∀ m : ℕ, A047299 ((m + 5) + 1) = A047299 (m + 1) + 7 := by
    intro m
    simp only [A047299, P833141866872838248.a, SequenceMachineLib.memo_apply, show (m + 5) + 1 - 1 = m + 5 by omega, show m + 1 - 1 = m by omega]
    rw [← Int.floor_add_intCast]
    congr 1
    push_cast
    ring
  intro n
  induction n using Nat.strong_induction_on
  rename_i n IH
  by_cases hn : n < 5
  · interval_cases n <;> simp [P4089325528488715945.a, SequenceMachineLib.memo_apply, Finset.sum_range_succ, hf0, hf1, hf2, hf3, hf4, hf5, A047299, P833141866872838248.a] <;> norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    have hcast : ((P4089325528488715945.a (m + 5) : ℕ) : ℤ) = (P4089325528488715945.a m : ℤ) + 7 := by
      rw [ha_step m]
      push_cast
      ring
    have IHm := IH m (by omega)
    rw [hcast, IHm, hrhs_step m]
