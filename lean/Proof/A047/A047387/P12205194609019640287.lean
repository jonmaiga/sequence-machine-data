import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[gcd(3, ∑[n])]-2` -/
theorem A047387.P12205194609019640287.correct : A047387.P12205194609019640287.Spec := by
  intro n
  have hf2 : ∀ j : ℕ, P12205194609019640287.f2 j = j := by
    intro j
    simp [P12205194609019640287.f2]
  have hgcd_add : ∀ x k : ℕ, Nat.gcd 3 (x + 3 * k) = Nat.gcd 3 x := by
    intro x k
    rw [mul_comm 3 k]
    exact Nat.gcd_add_mul_right_right 3 x k
  have hf_period : ∀ n : ℕ,
      P12205194609019640287.f1 (n + 1 + 1 + 1) = P12205194609019640287.f1 n := by
    intro n
    have hsum : (∑ j ∈ Finset.range (n + 1 + 1 + 1 + 1), P12205194609019640287.f2 j) =
        (∑ j ∈ Finset.range (n + 1), P12205194609019640287.f2 j) + 3 * (n + 2) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        hf2 (n + 1 + 1 + 1), hf2 (n + 1 + 1), hf2 (n + 1)]
      ring
    simp only [P12205194609019640287.f1, SequenceMachineLib.memo_apply]
    rw [hsum, hgcd_add]
  have hv0 : P12205194609019640287.f1 0 = 3 := by
    norm_num [P12205194609019640287.f1, P12205194609019640287.f2, Finset.sum_range_succ]
  have hv1 : P12205194609019640287.f1 1 = 1 := by
    norm_num [P12205194609019640287.f1, P12205194609019640287.f2, Finset.sum_range_succ]
  have hv2 : P12205194609019640287.f1 2 = 3 := by
    norm_num [P12205194609019640287.f1, P12205194609019640287.f2, Finset.sum_range_succ]
  have hv3 : P12205194609019640287.f1 3 = 3 := by
    norm_num [P12205194609019640287.f1, P12205194609019640287.f2, Finset.sum_range_succ]
  have ha0 : P12205194609019640287.a 0 = 1 := by
    norm_num [P12205194609019640287.a, Finset.sum_range_succ, hv0]
  have ha1 : P12205194609019640287.a 1 = 2 := by
    norm_num [P12205194609019640287.a, Finset.sum_range_succ, hv0, hv1]
  have ha2 : P12205194609019640287.a 2 = 5 := by
    norm_num [P12205194609019640287.a, Finset.sum_range_succ, hv0, hv1, hv2]
  have ha3 : P12205194609019640287.a 3 = 8 := by
    norm_num [P12205194609019640287.a, Finset.sum_range_succ, hv0, hv1, hv2, hv3]
  have ha_step : ∀ n : ℕ, P12205194609019640287.a (n + 1) =
      P12205194609019640287.a n + (P12205194609019640287.f1 (n + 1) : ℤ) := by
    intro n
    simp only [P12205194609019640287.a, SequenceMachineLib.memo_apply]
    rw [Finset.sum_range_succ]
    push_cast
    ring
  have hb0 : P11567559832869142688.a 0 = 1 := by
    show SequenceMachineLib.rec [1, 2, 5, 8]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 0 = 1
    rw [SequenceMachineLib.rec_of_lt _ _
      (show (0 : ℕ) < ([1, 2, 5, 8] : List ℤ).length by norm_num)]
    rfl
  have hb1 : P11567559832869142688.a 1 = 2 := by
    show SequenceMachineLib.rec [1, 2, 5, 8]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 1 = 2
    rw [SequenceMachineLib.rec_of_lt _ _
      (show (1 : ℕ) < ([1, 2, 5, 8] : List ℤ).length by norm_num)]
    rfl
  have hb2 : P11567559832869142688.a 2 = 5 := by
    show SequenceMachineLib.rec [1, 2, 5, 8]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 2 = 5
    rw [SequenceMachineLib.rec_of_lt _ _
      (show (2 : ℕ) < ([1, 2, 5, 8] : List ℤ).length by norm_num)]
    rfl
  have hb3 : P11567559832869142688.a 3 = 8 := by
    show SequenceMachineLib.rec [1, 2, 5, 8]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 3 = 8
    rw [SequenceMachineLib.rec_of_lt _ _
      (show (3 : ℕ) < ([1, 2, 5, 8] : List ℤ).length by norm_num)]
    rfl
  have hB : ∀ n : ℕ, 4 ≤ n → P11567559832869142688.a n =
      P11567559832869142688.a (n - 1) + P11567559832869142688.a (n - 3) -
        P11567559832869142688.a (n - 4) := by
    intro n hn
    show SequenceMachineLib.rec [1, 2, 5, 8]
        (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) n =
      SequenceMachineLib.rec [1, 2, 5, 8]
          (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n - 1) +
        SequenceMachineLib.rec [1, 2, 5, 8]
          (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n - 3) -
        SequenceMachineLib.rec [1, 2, 5, 8]
          (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n - 4)
    rw [SequenceMachineLib.rec_of_le _ _
      (show ([1, 2, 5, 8] : List ℤ).length ≤ n by simpa using hn)]
    have hlt1 : n - 1 < n := by omega
    have hlt2 : n - 3 < n := by omega
    have hlt3 : n - 4 < n := by omega
    dsimp only
    rw [if_pos hlt1, if_pos hlt2, if_pos hlt3]
  have hA : ∀ m : ℕ, A047387 (m + 1) = P11567559832869142688.a m := by
    intro m
    simp [A047387]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [hA n]
    have ihB : ∀ m : ℕ, m < n →
        P12205194609019640287.a m = P11567559832869142688.a m := by
      intro m hm
      rw [← hA m]
      exact ih m hm
    by_cases hn : n < 4
    · interval_cases n <;> simp [ha0, ha1, ha2, ha3, hb0, hb1, hb2, hb3]
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
      have ih3 : P12205194609019640287.a (k + 3) = P11567559832869142688.a (k + 3) :=
        ihB (k + 3) (by omega)
      have ih1 : P12205194609019640287.a (k + 1) = P11567559832869142688.a (k + 1) :=
        ihB (k + 1) (by omega)
      have ih0 : P12205194609019640287.a k = P11567559832869142688.a k :=
        ihB k (by omega)
      have hBk : P11567559832869142688.a (k + 4) =
          P11567559832869142688.a (k + 3) + P11567559832869142688.a (k + 1) -
            P11567559832869142688.a k := by
        have h := hB (k + 4) (by omega)
        rw [show k + 4 - 1 = k + 3 by omega, show k + 4 - 3 = k + 1 by omega,
          show k + 4 - 4 = k by omega] at h
        exact h
      have has1 : P12205194609019640287.a (k + 4) =
          P12205194609019640287.a (k + 3) +
            (P12205194609019640287.f1 (k + 4) : ℤ) :=
        ha_step (k + 3)
      have has2 : P12205194609019640287.a (k + 1) =
          P12205194609019640287.a k + (P12205194609019640287.f1 (k + 1) : ℤ) :=
        ha_step k
      have hfper : P12205194609019640287.f1 (k + 4) =
          P12205194609019640287.f1 (k + 1) :=
        hf_period (k + 1)
      rw [hBk, ← ih3, ← ih1, ← ih0, has1, hfper, has2]
      ring
