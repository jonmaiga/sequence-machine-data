import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[a(∑[(-1)^n])²+1]` with `a(0)=1` -/
theorem A047356.P10916626480372069959.correct : A047356.P10916626480372069959.Spec := by
  intro n
  have hpodd : ∀ k : ℕ, (-1 : ℤ) ^ (2 * k + 1) = -1 := by
    intro k
    have h : (-1 : ℤ) ^ (2 * k) = 1 := by
      rw [pow_mul]
      simp
    rw [pow_add, h]
    simp
  have hpeven : ∀ k : ℕ, (-1 : ℤ) ^ (2 * k + 2) = 1 := by
    intro k
    have h : (-1 : ℤ) ^ (2 * k) = 1 := by
      rw [pow_mul]
      simp
    rw [pow_add, h]
    simp
  have hS_even : ∀ k : ℕ,
      ∑ j ∈ Finset.range (2 * k + 1), A047356.P10916626480372069959.f2 j = 1 := by
    intro k
    induction k with
    | zero =>
      simp [A047356.P10916626480372069959.f2]
    | succ k ih =>
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by ring,
        Finset.sum_range_succ, Finset.sum_range_succ, ih]
      simp only [A047356.P10916626480372069959.f2, SequenceMachineLib.memo_apply]
      rw [hpodd k, show 2 * k + 1 + 1 = 2 * k + 2 by ring, hpeven k]
      norm_num
  have hS_odd : ∀ k : ℕ,
      ∑ j ∈ Finset.range (2 * k + 2), A047356.P10916626480372069959.f2 j = 0 := by
    intro k
    rw [show 2 * k + 2 = (2 * k + 1) + 1 by ring, Finset.sum_range_succ, hS_even k]
    simp only [A047356.P10916626480372069959.f2, SequenceMachineLib.memo_apply]
    rw [hpodd k]
    norm_num
  have hf1_zero : A047356.P10916626480372069959.f1 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [1]
      (fun n f1 => f1 (∑ j ∈ Finset.range (n + 1), A047356.P10916626480372069959.f2 j).toNat ^ 2 + 1)
      (n := 0) (by simp)
    simpa [A047356.P10916626480372069959.f1] using h
  have hf1_step : ∀ n : ℕ,
      (∑ j ∈ Finset.range (n + 1), A047356.P10916626480372069959.f2 j).toNat < n →
      A047356.P10916626480372069959.f1 n =
        (A047356.P10916626480372069959.f1
          (∑ j ∈ Finset.range (n + 1), A047356.P10916626480372069959.f2 j).toNat) ^ 2 + 1 := by
    intro n hn
    have hpos : 1 ≤ n := by omega
    have h := SequenceMachineLib.rec_of_le (α := ℕ) [1]
      (fun n f1 => f1 (∑ j ∈ Finset.range (n + 1), A047356.P10916626480372069959.f2 j).toNat ^ 2 + 1)
      (n := n) (by simpa using hpos)
    simpa [A047356.P10916626480372069959.f1, hn] using h
  have hf1_odd : ∀ k : ℕ, A047356.P10916626480372069959.f1 (2 * k + 1) = 2 := by
    intro k
    have hs_sum : ∑ j ∈ Finset.range ((2 * k + 1) + 1),
        A047356.P10916626480372069959.f2 j = 0 := by
      rw [show (2 * k + 1) + 1 = 2 * k + 2 by ring]
      exact hS_odd k
    have hto : (∑ j ∈ Finset.range ((2 * k + 1) + 1),
        A047356.P10916626480372069959.f2 j).toNat = 0 := by
      simp [hs_sum]
    have hslt : (∑ j ∈ Finset.range ((2 * k + 1) + 1),
        A047356.P10916626480372069959.f2 j).toNat < 2 * k + 1 := by
      rw [hto]
      omega
    have hstep := hf1_step (2 * k + 1) hslt
    rw [hto] at hstep
    simp [hf1_zero] at hstep
    exact hstep
  have hf1_one : A047356.P10916626480372069959.f1 1 = 2 := by
    simpa using hf1_odd 0
  have hf1_even : ∀ k : ℕ, A047356.P10916626480372069959.f1 (2 * k + 2) = 5 := by
    intro k
    have hs_sum : ∑ j ∈ Finset.range ((2 * k + 2) + 1),
        A047356.P10916626480372069959.f2 j = 1 := by
      rw [show (2 * k + 2) + 1 = 2 * (k + 1) + 1 by ring]
      exact hS_even (k + 1)
    have hto : (∑ j ∈ Finset.range ((2 * k + 2) + 1),
        A047356.P10916626480372069959.f2 j).toNat = 1 := by
      simp [hs_sum]
    have hslt : (∑ j ∈ Finset.range ((2 * k + 2) + 1),
        A047356.P10916626480372069959.f2 j).toNat < 2 * k + 2 := by
      rw [hto]
      omega
    have hstep := hf1_step (2 * k + 2) hslt
    rw [hto] at hstep
    simp [hf1_one] at hstep
    exact hstep
  have ha_succ : ∀ m : ℕ,
      A047356.P10916626480372069959.a (m + 1) =
        A047356.P10916626480372069959.a m +
          A047356.P10916626480372069959.f1 (m + 1) := by
    intro m
    simp only [A047356.P10916626480372069959.a, SequenceMachineLib.memo_apply]
    rw [Finset.sum_range_succ]
  have ha_even : ∀ k : ℕ, A047356.P10916626480372069959.a (2 * k) = 7 * k + 1 := by
    intro k
    induction k with
    | zero =>
      simp [A047356.P10916626480372069959.a, hf1_zero]
    | succ k ih =>
      have h1 : A047356.P10916626480372069959.a (2 * k + 1) = 7 * k + 3 := by
        have hs := ha_succ (2 * k)
        rw [ih, hf1_odd k] at hs
        omega
      have h2 := ha_succ (2 * k + 1)
      rw [h1] at h2
      have hf : A047356.P10916626480372069959.f1 (2 * k + 1 + 1) = 5 := by
        rw [show 2 * k + 1 + 1 = 2 * k + 2 by ring]
        exact hf1_even k
      rw [hf] at h2
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, h2]
      ring
  have ha_odd : ∀ k : ℕ, A047356.P10916626480372069959.a (2 * k + 1) = 7 * k + 3 := by
    intro k
    have hs := ha_succ (2 * k)
    rw [ha_even k, hf1_odd k] at hs
    omega
  have hB_zero : A047356.P11937709800670156664.a 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [1]
      (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 10)
      (n := 0) (by simp)
    simpa [A047356.P11937709800670156664.a] using h
  have hB_step : ∀ m : ℕ, 1 ≤ m →
      A047356.P11937709800670156664.a m =
        (7 * (m + 1) : ℤ) - A047356.P11937709800670156664.a (m - 1) - 10 := by
    intro m hm
    have hlt : m - 1 < m := by omega
    have h := SequenceMachineLib.rec_of_le (α := ℤ) [1]
      (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 10)
      (n := m) (by simpa using hm)
    simpa [A047356.P11937709800670156664.a, hlt] using h
  have hB_even : ∀ k : ℕ,
      A047356.P11937709800670156664.a (2 * k) = 7 * (k : ℤ) + 1 := by
    intro k
    induction k with
    | zero =>
      simp [hB_zero]
    | succ k ih =>
      have hodd : A047356.P11937709800670156664.a (2 * k + 1) = 7 * (k : ℤ) + 3 := by
        have hs := hB_step (2 * k + 1) (by omega)
        rw [show 2 * k + 1 - 1 = 2 * k by omega, ih] at hs
        push_cast at hs
        push_cast
        linarith [hs]
      have hs := hB_step (2 * (k + 1)) (by omega)
      rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, hodd] at hs
      push_cast at hs
      push_cast
      linarith [hs]
  have hB_odd : ∀ k : ℕ,
      A047356.P11937709800670156664.a (2 * k + 1) = 7 * (k : ℤ) + 3 := by
    intro k
    have hs := hB_step (2 * k + 1) (by omega)
    rw [show 2 * k + 1 - 1 = 2 * k by omega, hB_even k] at hs
    push_cast at hs
    push_cast
    linarith [hs]
  have hcase : (∃ k : ℕ, n = 2 * k) ∨ (∃ k : ℕ, n = 2 * k + 1) := by
    have hmod : n % 2 = 0 ∨ n % 2 = 1 := by omega
    cases hmod with
    | inl h =>
      left
      exact ⟨n / 2, by omega⟩
    | inr h =>
      right
      exact ⟨n / 2, by omega⟩
  rcases hcase with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have htarget : A047356 (2 * k + 1) = 7 * (k : ℤ) + 1 := by
      show A047356.P11937709800670156664.a (2 * k + 1 - 1) = 7 * (k : ℤ) + 1
      rw [show 2 * k + 1 - 1 = 2 * k by omega]
      exact hB_even k
    rw [htarget, ha_even k]
    push_cast; ring
  · have htarget : A047356 (2 * k + 1 + 1) = 7 * (k : ℤ) + 3 := by
      show A047356.P11937709800670156664.a (2 * k + 1 + 1 - 1) = 7 * (k : ℤ) + 3
      rw [show 2 * k + 1 + 1 - 1 = 2 * k + 1 by omega]
      exact hB_odd k
    rw [htarget, ha_odd k]
    push_cast; ring
