import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[floor(a(n-3))]` with `a(0)=0, a(1)=1, a(2)=2, a(3)=3` -/
theorem A047242.P4670294286559470810.correct : A047242.P4670294286559470810.Spec := by
  unfold P4670294286559470810.Spec
  have hf0 : P4670294286559470810.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 3] : List ℕ) (fun n f1 => f1 (n - 3)) (show (0 : ℕ) < ([0, 1, 2, 3] : List ℕ).length by decide)
    exact h
  have hf1 : P4670294286559470810.f1 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 3] : List ℕ) (fun n f1 => f1 (n - 3)) (show (1 : ℕ) < ([0, 1, 2, 3] : List ℕ).length by decide)
    exact h
  have hf2 : P4670294286559470810.f1 2 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 3] : List ℕ) (fun n f1 => f1 (n - 3)) (show (2 : ℕ) < ([0, 1, 2, 3] : List ℕ).length by decide)
    exact h
  have hf3 : P4670294286559470810.f1 3 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 2, 3] : List ℕ) (fun n f1 => f1 (n - 3)) (show (3 : ℕ) < ([0, 1, 2, 3] : List ℕ).length by decide)
    exact h
  have hstep : ∀ n : ℕ, P4670294286559470810.f1 (n + 4) = P4670294286559470810.f1 (n + 1) := by
    intro n
    have h := SequenceMachineLib.rec_of_le ([0, 1, 2, 3] : List ℕ) (fun n f1 => f1 (n - 3)) (show ([0, 1, 2, 3] : List ℕ).length ≤ n + 4 by simp)
    simp [show n + 1 < n + 4 by omega, show n + 4 - 3 = n + 1 by omega] at h
    exact h
  have hf : ∀ n : ℕ, P4670294286559470810.f1 (n + 1) = 1 + n % 3 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 3
      · interval_cases n
        · simp [hf1]
        · simp [hf2]
        · simp [hf3]
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
        rw [show m + 3 + 1 = m + 4 by omega, hstep m, ih m (by omega), show (m + 3) % 3 = m % 3 by omega]
  have hfloor : ∀ m : ℕ, ⌊(m : ℚ) / 3⌋ = ((m / 3 : ℕ) : ℤ) := by
    intro m
    rw [Int.floor_eq_iff]
    constructor
    · rw [le_div_iff₀ (by norm_num : (0 : ℚ) < 3)]
      exact_mod_cast (show (m / 3) * 3 ≤ m by omega)
    · rw [div_lt_iff₀ (by norm_num : (0 : ℚ) < 3)]
      exact_mod_cast (show m < (m / 3 + 1) * 3 by omega)
  have hsum : ∀ n : ℕ, (∑ j ∈ Finset.range (n + 1), (P4670294286559470810.f1 j : ℤ)) = (n : ℤ) + ((n / 3 : ℕ) : ℤ) + (((2 * n) / 3 : ℕ) : ℤ) := by
    intro n
    induction n with
    | zero => norm_num [Finset.sum_range_one, hf0]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      have hfn : (P4670294286559470810.f1 (n + 1) : ℤ) = 1 + ((n % 3 : ℕ) : ℤ) := by
        rw [hf n]
        push_cast
        ring
      rw [hfn]
      have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by
        have hlt : n % 3 < 3 := Nat.mod_lt n (by norm_num)
        omega
      rcases hmod with hc | hc | hc
      · have hd1 : (n + 1) / 3 = n / 3 := by omega
        have hd2 : 2 * (n + 1) / 3 = 2 * n / 3 := by omega
        rw [hd1, hd2, hc]
        push_cast
        ring
      · have hd1 : (n + 1) / 3 = n / 3 := by omega
        have hd2 : 2 * (n + 1) / 3 = 2 * n / 3 + 1 := by omega
        rw [hd1, hd2, hc]
        push_cast
        ring
      · have hd1 : (n + 1) / 3 = n / 3 + 1 := by omega
        have hd2 : 2 * (n + 1) / 3 = 2 * n / 3 + 1 := by omega
        rw [hd1, hd2, hc]
        push_cast
        ring
  intro n
  have ha : (P4670294286559470810.a n : ℤ) = ∑ j ∈ Finset.range (n + 1), (P4670294286559470810.f1 j : ℤ) := by
    unfold P4670294286559470810.a
    simp only [SequenceMachineLib.memo_apply]
    push_cast
    rfl
  have hrhs : A047242 (n + 1) = (n : ℤ) + ((n / 3 : ℕ) : ℤ) + (((2 * n) / 3 : ℕ) : ℤ) := by
    simp only [A047242, A047242.P3888921886104642664.a, SequenceMachineLib.memo_apply, show n + 1 - 1 = n by omega]
    rw [hfloor n, show (((2 * (n + 1) : ℤ) - 2 : ℚ) / 3) = ((2 * n : ℕ) : ℚ) / 3 by push_cast; ring, hfloor (2 * n)]
  rw [ha, hsum n, hrhs]
