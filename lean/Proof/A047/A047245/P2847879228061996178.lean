import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[(dr(1-n)%3)!²]` -/
theorem A047245.P2847879228061996178.correct : A047245.P2847879228061996178.Spec := by
  intro n
  have hf : ∀ j, P2847879228061996178.f1 j = if j % 3 = 0 ∧ j ≠ 0 then 4 else 1 := by
    intro j
    by_cases hj0 : j = 0
    · subst hj0
      simp only [P2847879228061996178.f1, SequenceMachineLib.memo_apply]
      decide
    · by_cases hj1 : j = 1
      · subst hj1
        simp only [P2847879228061996178.f1, SequenceMachineLib.memo_apply]
        decide
      · obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
        have hDR : SequenceMachineLib.digitalRoot (1 - ((k + 2 : ℕ) : ℤ)) = 1 + k % 9 := by
          unfold SequenceMachineLib.digitalRoot
          have hne : (1 - ((k + 2 : ℕ) : ℤ)) ≠ 0 := by
            push_cast
            omega
          rw [if_neg hne]
          have hnat : (1 - ((k + 2 : ℕ) : ℤ)).natAbs = k + 1 := by
            have h1 : (1 - ((k + 2 : ℕ) : ℤ)) = -(((k + 1 : ℕ) : ℤ)) := by
              push_cast
              ring
            simp only [h1, Int.natAbs_neg, Int.natAbs_natCast]
          rw [hnat]
          simp
        have hfunfold : P2847879228061996178.f1 (k + 2) =
            Nat.factorial ((1 + k % 9) % 3) ^ 2 := by
          simp only [P2847879228061996178.f1, SequenceMachineLib.memo_apply]
          rw [hDR]
        rw [hfunfold]
        have hkcases : (k + 2) % 3 = 0 ∨ (k + 2) % 3 = 1 ∨ (k + 2) % 3 = 2 := by
          have hlt : (k + 2) % 3 < 3 := Nat.mod_lt _ (by norm_num)
          omega
        rcases hkcases with hc | hc | hc
        · have hd : (1 + k % 9) % 3 = 2 := by omega
          rw [hd, if_pos ⟨hc, by omega⟩]
          decide
        · have hd : (1 + k % 9) % 3 = 0 := by omega
          have hneg : ¬ ((k + 2) % 3 = 0 ∧ k + 2 ≠ 0) := by
            rintro ⟨hcon, _⟩
            omega
          rw [hd, if_neg hneg]
          decide
        · have hd : (1 + k % 9) % 3 = 1 := by omega
          have hneg : ¬ ((k + 2) % 3 = 0 ∧ k + 2 ≠ 0) := by
            rintro ⟨hcon, _⟩
            omega
          rw [hd, if_neg hneg]
          decide
  have ha_form : ∀ m, (P2847879228061996178.a m : ℤ) =
      (m : ℤ) + 1 + 3 * ((m / 3 : ℕ) : ℤ) := by
    intro m
    induction m with
    | zero =>
      have hf0 : P2847879228061996178.f1 0 = 1 := by
        simp [hf 0]
      simp only [P2847879228061996178.a, SequenceMachineLib.memo_apply]
      simp [Finset.sum_range_succ, hf0]
    | succ m ih =>
      have hstep : (P2847879228061996178.a (m + 1) : ℤ) =
          (P2847879228061996178.a m : ℤ) + ((P2847879228061996178.f1 (m + 1) : ℕ) : ℤ) := by
        simp only [P2847879228061996178.a, SequenceMachineLib.memo_apply]
        rw [Finset.sum_range_succ]
        push_cast
        ring
      rw [hstep, ih, hf (m + 1)]
      by_cases h : (m + 1) % 3 = 0
      · rw [if_pos ⟨h, by omega⟩]
        have hdiv : (m + 1) / 3 = m / 3 + 1 := by omega
        rw [hdiv]
        push_cast
        ring
      · have hneg : ¬ ((m + 1) % 3 = 0 ∧ m + 1 ≠ 0) := by
          rintro ⟨hcon, _⟩
          exact h hcon
        rw [if_neg hneg]
        have hdiv : (m + 1) / 3 = m / 3 := by omega
        rw [hdiv]
        push_cast
        ring
  have hA : A047245 (n + 1) = P17271376881862961864.a n := by
    simp [A047245]
  have hn_eq : n = 3 * (n / 3) + n % 3 := by
    have h := Nat.mod_add_div n 3
    omega
  have hr_lt : n % 3 < 3 := Nat.mod_lt n (by norm_num)
  have hrq : ((n % 3 : ℕ) : ℚ) < 3 := by exact_mod_cast hr_lt
  have hrq0 : (0 : ℚ) ≤ ((n % 3 : ℕ) : ℚ) := by
    exact_mod_cast Nat.zero_le (n % 3)
  have hcast : (n : ℚ) = 3 * ((n / 3 : ℕ) : ℚ) + ((n % 3 : ℕ) : ℚ) := by
    exact_mod_cast hn_eq
  have hinner : ⌊(n : ℚ) / 3⌋ = ((n / 3 : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff]
    have hcastZ : (((n / 3 : ℕ) : ℤ) : ℚ) = ((n / 3 : ℕ) : ℚ) := by norm_cast
    rw [hcastZ]
    have hexp : (n : ℚ) / 3 = ((n / 3 : ℕ) : ℚ) + ((n % 3 : ℕ) : ℚ) / 3 := by
      rw [hcast]
      ring
    rw [hexp]
    constructor <;> linarith
  rw [ha_form n, hA]
  simp only [P17271376881862961864.a, SequenceMachineLib.memo_apply]
  rw [hinner]
  ring
