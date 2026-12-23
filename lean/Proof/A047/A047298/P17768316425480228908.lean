import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[floor(a(n-4))]` with `a(0)=1, a(1)=2, a(2)=1, a(3)=2, a(4)=2` -/
theorem A047298.P17768316425480228908.correct : A047298.P17768316425480228908.Spec := by
  unfold P17768316425480228908.Spec
  have hf0 : P17768316425480228908.f1 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 1, 2, 2] : List ℕ) (fun n f1 => f1 (n - 4)) (show (0 : ℕ) < ([1, 2, 1, 2, 2] : List ℕ).length by decide)
    exact h
  have hf1 : P17768316425480228908.f1 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 1, 2, 2] : List ℕ) (fun n f1 => f1 (n - 4)) (show (1 : ℕ) < ([1, 2, 1, 2, 2] : List ℕ).length by decide)
    exact h
  have hf2 : P17768316425480228908.f1 2 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 1, 2, 2] : List ℕ) (fun n f1 => f1 (n - 4)) (show (2 : ℕ) < ([1, 2, 1, 2, 2] : List ℕ).length by decide)
    exact h
  have hf3 : P17768316425480228908.f1 3 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 1, 2, 2] : List ℕ) (fun n f1 => f1 (n - 4)) (show (3 : ℕ) < ([1, 2, 1, 2, 2] : List ℕ).length by decide)
    exact h
  have hf4 : P17768316425480228908.f1 4 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 2, 1, 2, 2] : List ℕ) (fun n f1 => f1 (n - 4)) (show (4 : ℕ) < ([1, 2, 1, 2, 2] : List ℕ).length by decide)
    exact h
  have hf_step : ∀ n : ℕ, 5 ≤ n → P17768316425480228908.f1 n = P17768316425480228908.f1 (n - 4) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le ([1, 2, 1, 2, 2] : List ℕ) (fun n f1 => f1 (n - 4)) (show ([1, 2, 1, 2, 2] : List ℕ).length ≤ n by simpa using hn)
    simp [show n - 4 < n by omega] at h
    exact h
  have hf : ∀ n : ℕ, P17768316425480228908.f1 n = if n = 0 then 1 else if n % 4 = 2 then 1 else 2 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 5
      · interval_cases n <;> norm_num [hf0, hf1, hf2, hf3, hf4]
      · have hn5 : 5 ≤ n := by omega
        rw [hf_step n hn5, ih (n - 4) (by omega)]
        have hmod : (n - 4) % 4 = n % 4 := by omega
        have h1 : n - 4 ≠ 0 := by omega
        have h2 : n ≠ 0 := by omega
        simp [h1, h2, hmod]
  have hblock : ∀ m : ℕ, P17768316425480228908.f1 (m + 1) + P17768316425480228908.f1 (m + 2) + P17768316425480228908.f1 (m + 3) + P17768316425480228908.f1 (m + 4) = 7 := by
    intro m
    rw [hf (m + 1), hf (m + 2), hf (m + 3), hf (m + 4)]
    have hm : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
    rcases hm with hm | hm | hm | hm
    · have e1 : (m + 1) % 4 = 1 := by omega
      have e2 : (m + 2) % 4 = 2 := by omega
      have e3 : (m + 3) % 4 = 3 := by omega
      have e4 : (m + 4) % 4 = 0 := by omega
      simp [e1, e2, e3, e4, show m + 1 ≠ 0 by omega, show m + 2 ≠ 0 by omega, show m + 3 ≠ 0 by omega, show m + 4 ≠ 0 by omega]
    · have e1 : (m + 1) % 4 = 2 := by omega
      have e2 : (m + 2) % 4 = 3 := by omega
      have e3 : (m + 3) % 4 = 0 := by omega
      have e4 : (m + 4) % 4 = 1 := by omega
      simp [e1, e2, e3, e4, show m + 1 ≠ 0 by omega, show m + 2 ≠ 0 by omega, show m + 3 ≠ 0 by omega, show m + 4 ≠ 0 by omega]
    · have e1 : (m + 1) % 4 = 3 := by omega
      have e2 : (m + 2) % 4 = 0 := by omega
      have e3 : (m + 3) % 4 = 1 := by omega
      have e4 : (m + 4) % 4 = 2 := by omega
      simp [e1, e2, e3, e4, show m + 1 ≠ 0 by omega, show m + 2 ≠ 0 by omega, show m + 3 ≠ 0 by omega, show m + 4 ≠ 0 by omega]
    · have e1 : (m + 1) % 4 = 0 := by omega
      have e2 : (m + 2) % 4 = 1 := by omega
      have e3 : (m + 3) % 4 = 2 := by omega
      have e4 : (m + 4) % 4 = 3 := by omega
      simp [e1, e2, e3, e4, show m + 1 ≠ 0 by omega, show m + 2 ≠ 0 by omega, show m + 3 ≠ 0 by omega, show m + 4 ≠ 0 by omega]
  have ha_eq : ∀ n : ℕ, P17768316425480228908.a n = ∑ j ∈ Finset.range (n + 1), P17768316425480228908.f1 j := by
    intro n
    simp [P17768316425480228908.a]
  have ha_succ : ∀ n : ℕ, P17768316425480228908.a (n + 1) = P17768316425480228908.a n + P17768316425480228908.f1 (n + 1) := by
    intro n
    rw [ha_eq (n + 1), ha_eq n, Finset.sum_range_succ]
  have ha4 : ∀ n : ℕ, P17768316425480228908.a (n + 4) = P17768316425480228908.a n + 7 := by
    intro n
    have e := hblock n
    calc
      P17768316425480228908.a (n + 4) = P17768316425480228908.a (n + 3) + P17768316425480228908.f1 (n + 4) := by
        rw [show n + 4 = (n + 3) + 1 by omega, ha_succ (n + 3)]
      _ = (P17768316425480228908.a (n + 2) + P17768316425480228908.f1 (n + 3)) + P17768316425480228908.f1 (n + 4) := by
        rw [show n + 3 = (n + 2) + 1 by omega, ha_succ (n + 2)]
      _ = ((P17768316425480228908.a (n + 1) + P17768316425480228908.f1 (n + 2)) + P17768316425480228908.f1 (n + 3)) + P17768316425480228908.f1 (n + 4) := by
        rw [show n + 2 = (n + 1) + 1 by omega, ha_succ (n + 1)]
      _ = (((P17768316425480228908.a n + P17768316425480228908.f1 (n + 1)) + P17768316425480228908.f1 (n + 2)) + P17768316425480228908.f1 (n + 3)) + P17768316425480228908.f1 (n + 4) := by
        rw [ha_succ n]
      _ = P17768316425480228908.a n + 7 := by omega
  have ha0 : P17768316425480228908.a 0 = 1 := by
    simp [ha_eq, Finset.sum_range_succ, hf0]
  have ha1v : P17768316425480228908.a 1 = 3 := by
    simp [ha_eq, Finset.sum_range_succ, hf0, hf1]
  have ha2v : P17768316425480228908.a 2 = 4 := by
    simp [ha_eq, Finset.sum_range_succ, hf0, hf1, hf2]
  have ha3v : P17768316425480228908.a 3 = 6 := by
    simp [ha_eq, Finset.sum_range_succ, hf0, hf1, hf2, hf3]
  have hR : ∀ n : ℕ, A047298 (n + 1) = ⌈(⌈(7 * n + 2 : ℚ) / 2⌉ : ℚ) / 2⌉ := by
    intro n
    simp only [A047298, A047298.P550719812268701662.a, SequenceMachineLib.memo_apply, show n + 1 - 1 = n by omega]
  have hceil_add : ∀ (x : ℚ) (k : ℤ), ⌈x + (k : ℚ)⌉ = ⌈x⌉ + k := by
    intro x k
    apply le_antisymm
    · rw [Int.ceil_le]
      have hx : x ≤ (⌈x⌉ : ℚ) := Int.le_ceil x
      push_cast
      linarith
    · have h1 : ⌈x⌉ ≤ ⌈x + (k : ℚ)⌉ - k := by
        rw [Int.ceil_le]
        have h2 : x + (k : ℚ) ≤ (⌈x + (k : ℚ)⌉ : ℚ) := Int.le_ceil _
        push_cast
        linarith
      omega
  have hceil_step : ∀ n : ℕ, ⌈(⌈(7 * ((n + 4 : ℕ) : ℚ) + 2 : ℚ) / 2⌉ : ℚ) / 2⌉ = ⌈(⌈(7 * n + 2 : ℚ) / 2⌉ : ℚ) / 2⌉ + 7 := by
    intro n
    have hinner : ⌈(7 * ((n + 4 : ℕ) : ℚ) + 2 : ℚ) / 2⌉ = ⌈(7 * n + 2 : ℚ) / 2⌉ + 14 := by
      have e : (7 * ((n + 4 : ℕ) : ℚ) + 2 : ℚ) / 2 = (7 * n + 2 : ℚ) / 2 + ((14 : ℤ) : ℚ) := by
        push_cast
        ring
      rw [e, hceil_add]
    have e2 : (((⌈(7 * n + 2 : ℚ) / 2⌉ + 14 : ℤ) : ℚ) / 2) = ((⌈(7 * n + 2 : ℚ) / 2⌉ : ℚ) / 2) + ((7 : ℤ) : ℚ) := by
      push_cast
      ring
    rw [hinner, e2, hceil_add]
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < 4
    · interval_cases n <;> rw [hR] <;> norm_num [ha0, ha1v, ha2v, ha3v]
    · have ih' := ih (n - 4) (by omega)
      have hn4 : n - 4 + 4 = n := by omega
      have hsum := ha4 (n - 4)
      rw [hn4] at hsum
      have hRhs : A047298 (n + 1) = A047298 (n - 4 + 1) + 7 := by
        rw [hR n, hR (n - 4)]
        have hc := hceil_step (n - 4)
        rw [hn4] at hc
        exact hc
      rw [hRhs, ← ih', hsum]; push_cast <;> ring
