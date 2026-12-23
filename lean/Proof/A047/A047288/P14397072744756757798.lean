import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[C(2, and(1, n+1))²]+n` -/
theorem A047288.P14397072744756757798.correct : A047288.P14397072744756757798.Spec := by
  intro n
  have hB : ∀ m : ℕ, 1 ≤ m → A047288.P5430313875407042524.a m =
      7 * ((m : ℤ) + 1) - A047288.P5430313875407042524.a (m - 1) - 4 := by
    intro m hm
    have hlen : ([4] : List ℤ).length ≤ m := by simpa using hm
    have hrec := SequenceMachineLib.rec_of_le ([4] : List ℤ)
      (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 4) hlen
    simp only [A047288.P5430313875407042524.a]
    rw [hrec]
    show (7 * (m + 1) : ℤ) -
        (if m - 1 < m then A047288.P5430313875407042524.a (m - 1) else 0) - 4 =
      7 * ((m : ℤ) + 1) - A047288.P5430313875407042524.a (m - 1) - 4
    rw [if_pos (show m - 1 < m by omega)] <;> push_cast <;> ring
  have hB0 : A047288.P5430313875407042524.a 0 = 4 := by
    simpa [A047288.P5430313875407042524.a] using
      SequenceMachineLib.rec_of_lt ([4] : List ℤ)
        (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 4)
        (show 0 < ([4] : List ℤ).length by simp)
  have hB1val : A047288.P5430313875407042524.a 1 = 6 := by
    have h := hB 1 (by omega)
    simp only [show (1 : ℕ) - 1 = 0 by omega, hB0] at h
    omega
  have hland1 : ∀ m : ℕ, Nat.land 1 m = m % 2 := by
    intro m
    have hbit : ∀ i : ℕ, Nat.testBit 1 i = decide (i < 1) := by
      intro i
      by_cases hi : i < 1
      · interval_cases i <;> decide
      · have e : (1 : ℕ) % 2 ^ 1 = 1 := by norm_num
        rw [← e, Nat.testBit_mod_two_pow]
        simp [hi]
    apply Nat.eq_of_testBit_eq
    intro i
    show ((1 &&& m).testBit i) = (m % 2).testBit i
    rw [Nat.testBit_land, hbit i]
    have e : (2 : ℕ) = 2 ^ 1 := by norm_num
    rw [e, Nat.testBit_mod_two_pow]
  have hf : ∀ j : ℕ, P14397072744756757798.f1 j =
      (Nat.choose 2 ((j + 1) % 2)) ^ 2 := by
    intro j
    simp only [P14397072744756757798.f1, SequenceMachineLib.memo_apply, hland1]
  have hsum : ∀ k : ℕ, P14397072744756757798.f1 k +
      P14397072744756757798.f1 (k + 1) = 5 := by
    intro k
    rw [hf k, hf (k + 1)]
    have hk : k % 2 = 0 ∨ k % 2 = 1 := by omega
    rcases hk with hk | hk
    · have h1 : (k + 1) % 2 = 1 := by omega
      have h2 : (k + 1 + 1) % 2 = 0 := by omega
      rw [h1, h2] <;> decide
    · have h1 : (k + 1) % 2 = 0 := by omega
      have h2 : (k + 1 + 1) % 2 = 1 := by omega
      rw [h1, h2] <;> decide
  have hper : ∀ k : ℕ, P14397072744756757798.f1 (k + 2) =
      P14397072744756757798.f1 k := by
    intro k
    rw [hf (k + 2), hf k]
    have hmod : (k + 2 + 1) % 2 = (k + 1) % 2 := by omega
    rw [hmod]
  have ha_step : ∀ m : ℕ, P14397072744756757798.a (m + 1) =
      P14397072744756757798.a m + P14397072744756757798.f1 (m + 1) + 1 := by
    intro m
    simp only [P14397072744756757798.a, SequenceMachineLib.memo_apply,
      Finset.sum_range_succ] <;> ring
  have hL0 : P14397072744756757798.a 0 = 4 := by decide
  have hL1 : P14397072744756757798.a 1 = 6 := by decide
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < 2
    · interval_cases n
      · simp [A047288, hB0, hL0]
      · simp [A047288, hB1val, hL1]
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      have ihk := ih k (by omega)
      have hB2raw := hB (k + 2) (by omega)
      have hB1raw := hB (k + 1) (by omega)
      simp only [show k + 2 - 1 = k + 1 by omega] at hB2raw
      simp only [show k + 1 - 1 = k by omega] at hB1raw
      have hB7 : A047288.P5430313875407042524.a (k + 2) =
          A047288.P5430313875407042524.a k + 7 := by
        push_cast at hB2raw hB1raw
        omega
      have s2raw := ha_step (k + 1)
      have s1 := ha_step k
      simp only [show k + 1 + 1 = k + 2 by omega] at s2raw
      have hperk := hper k
      have hsumk := hsum k
      have hL7 : P14397072744756757798.a (k + 2) =
          P14397072744756757798.a k + 7 := by omega
      have hRHS : A047288 (k + 2 + 1) =
          A047288.P5430313875407042524.a (k + 2) := by
        simp only [A047288]
        congr 1
      have hRHS0 : A047288 (k + 1) =
          A047288.P5430313875407042524.a k := by
        simp only [A047288]
        congr 1
      rw [hRHS, hB7, hL7]
      push_cast
      rw [ihk, hRHS0]
