import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[gcd(2, C(n, 3))]-2` -/
theorem A047379.P5612045625729540727.correct : A047379.P5612045625729540727.Spec := by
  have hpair : ∀ j : ℕ,
      2 * ((Nat.choose j 2 : ℕ) : ℤ) = (j : ℤ) * ((j : ℤ) - 1) ∧
      6 * ((Nat.choose j 3 : ℕ) : ℤ) =
        (j : ℤ) * ((j : ℤ) - 1) * ((j : ℤ) - 2) := by
    intro j
    induction j with
    | zero => constructor <;> decide
    | succ j ih =>
      obtain ⟨ih2, ih3⟩ := ih
      constructor
      · have hp : Nat.choose (j + 1) 2 = Nat.choose j 1 + Nat.choose j 2 :=
          Nat.choose_succ_succ j 1
        rw [hp]
        simp only [Nat.cast_add, Nat.choose_one_right]
        push_cast
        linear_combination ih2
      · have hp : Nat.choose (j + 1) 3 = Nat.choose j 2 + Nat.choose j 3 :=
          Nat.choose_succ_succ j 2
        rw [hp]
        simp only [Nat.cast_add]
        push_cast
        linear_combination ih3 + 3 * ih2
  have hpar : ∀ j : ℕ,
      Nat.choose j 3 % 2 = if j % 4 = 3 then 1 else 0 := by
    intro j
    obtain ⟨q, r, hr, hj⟩ : ∃ q r : ℕ, r < 4 ∧ j = 4 * q + r :=
      ⟨j / 4, j % 4, Nat.mod_lt j (by norm_num), by omega⟩
    have h6 := (hpair j).2
    interval_cases r
    · have hjz : (j : ℤ) = 4 * (q : ℤ) := by exact_mod_cast hj
      obtain ⟨B, hB⟩ : ∃ B : ℤ,
          6 * ((Nat.choose j 3 : ℕ) : ℤ) = 8 * B :=
        ⟨(q : ℤ) * ((4 * (q : ℤ) - 1) * (2 * (q : ℤ) - 1)), by
          rw [h6, hjz]; ring⟩
      have hc : Nat.choose j 3 % 2 = 0 := by omega
      have hm : j % 4 = 0 := by omega
      rw [hc, hm]
      simp
    · have hjz : (j : ℤ) = 4 * (q : ℤ) + 1 := by exact_mod_cast hj
      obtain ⟨B, hB⟩ : ∃ B : ℤ,
          6 * ((Nat.choose j 3 : ℕ) : ℤ) = 4 * B :=
        ⟨(q : ℤ) * ((4 * (q : ℤ) + 1) * (4 * (q : ℤ) - 1)), by
          rw [h6, hjz]; ring⟩
      have hc : Nat.choose j 3 % 2 = 0 := by omega
      have hm : j % 4 = 1 := by omega
      rw [hc, hm]
      simp
    · have hjz : (j : ℤ) = 4 * (q : ℤ) + 2 := by exact_mod_cast hj
      obtain ⟨B, hB⟩ : ∃ B : ℤ,
          6 * ((Nat.choose j 3 : ℕ) : ℤ) = 8 * B :=
        ⟨(q : ℤ) * ((2 * (q : ℤ) + 1) * (4 * (q : ℤ) + 1)), by
          rw [h6, hjz]; ring⟩
      have hc : Nat.choose j 3 % 2 = 0 := by omega
      have hm : j % 4 = 2 := by omega
      rw [hc, hm]
      simp
    · have hjz : (j : ℤ) = 4 * (q : ℤ) + 3 := by exact_mod_cast hj
      obtain ⟨B, hB, hk⟩ : ∃ B : ℤ,
          6 * ((Nat.choose j 3 : ℕ) : ℤ) = 2 * B ∧
          B = 2 * (16 * (q : ℤ) ^ 3 + 24 * (q : ℤ) ^ 2 + 11 * (q : ℤ) + 1) + 1 :=
        ⟨(4 * (q : ℤ) + 3) * ((2 * (q : ℤ) + 1) * (4 * (q : ℤ) + 1)), by
          rw [h6, hjz]; ring, by ring⟩
      have hc : Nat.choose j 3 % 2 = 1 := by omega
      have hm : j % 4 = 3 := by omega
      rw [hc, hm]
      simp
  have hf : ∀ j : ℕ, P5612045625729540727.f1 j =
      if j % 4 = 3 then 1 else 2 := by
    intro j
    have hpc := hpar j
    by_cases hm : j % 4 = 3
    · have hc : Nat.choose j 3 % 2 = 1 := by
        rw [hpc, if_pos hm]
      rw [if_pos hm]
      simp only [P5612045625729540727.f1, SequenceMachineLib.memo_apply]
      rw [Nat.gcd_rec 2 (Nat.choose j 3), hc]
      decide
    · have hc : Nat.choose j 3 % 2 = 0 := by
        rw [hpc, if_neg hm]
      rw [if_neg hm]
      simp only [P5612045625729540727.f1, SequenceMachineLib.memo_apply]
      rw [Nat.gcd_rec 2 (Nat.choose j 3), hc]
      decide
  have ha_succ : ∀ m : ℕ, P5612045625729540727.a (m + 1) =
      P5612045625729540727.a m + (P5612045625729540727.f1 (m + 1) : ℤ) := by
    intro m
    simp only [P5612045625729540727.a, SequenceMachineLib.memo_apply]
    rw [show m + 1 + 1 = (m + 1) + 1 by omega, Finset.sum_range_succ]
    push_cast
    ring
  have hmain : ∀ n : ℕ, P5612045625729540727.a n =
      2 * (n : ℤ) - (((n + 1) / 4 : ℕ) : ℤ) := by
    intro n
    induction n with
    | zero =>
      have hf0 : P5612045625729540727.f1 0 = 2 := by
        rw [hf 0]
        norm_num
      simp [P5612045625729540727.a, hf0]
    | succ n ih =>
      rw [ha_succ n, ih, hf (n + 1)]
      by_cases hm : (n + 1) % 4 = 3
      · rw [if_pos hm]
        have hdiv : (n + 1 + 1) / 4 = (n + 1) / 4 + 1 := by omega
        have hdivZ : (((n + 1 + 1) / 4 : ℕ) : ℤ) =
            (((n + 1) / 4 : ℕ) : ℤ) + 1 := by exact_mod_cast hdiv
        push_cast
        omega
      · rw [if_neg hm]
        have hdiv : (n + 1 + 1) / 4 = (n + 1) / 4 := by omega
        have hdivZ : (((n + 1 + 1) / 4 : ℕ) : ℤ) =
            (((n + 1) / 4 : ℕ) : ℤ) := by exact_mod_cast hdiv
        push_cast
        omega
  intro n
  obtain ⟨q, r, hr, hj⟩ : ∃ q r : ℕ, r < 4 ∧ n + 1 = 4 * q + r :=
    ⟨(n + 1) / 4, (n + 1) % 4, Nat.mod_lt _ (by norm_num), by omega⟩
  have hdiv : (n + 1) / 4 = q := by omega
  have hnQ : (n : ℚ) = 4 * (q : ℚ) + (r : ℚ) - 1 := by
    have hcast : ((n + 1 : ℕ) : ℚ) = ((4 * q + r : ℕ) : ℚ) := by
      exact_mod_cast hj
    push_cast at hcast
    linarith
  rw [hmain n, hdiv]
  simp only [A047379, A047379.P17549480005259058231.a,
    SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  symm
  rw [Int.floor_eq_iff]
  have hrc : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases hrc with rfl | rfl | rfl | rfl <;> push_cast <;> rw [hnQ] <;>
    push_cast <;> constructor <;> linarith
