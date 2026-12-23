import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[ceil(5^((n-1)%2))]` -/
theorem A047239.P4441804081595330938.correct : A047239.P4441804081595330938.Spec := by
  intro n
  have hf0 : A047239.P4441804081595330938.f1 0 = 1 := by
    have ht : Int.tmod (((0 : ℕ) : ℤ) - 1) 2 = -1 := by decide
    simp only [A047239.P4441804081595330938.f1, SequenceMachineLib.memo_apply]
    rw [ht, show (5 : ℚ) ^ (-1 : ℤ) = 1 / 5 by norm_num, Int.ceil_eq_iff]
    norm_num
  have hf_odd : ∀ k : ℕ, A047239.P4441804081595330938.f1 (2 * k + 1) = 1 := by
    intro k
    have hform : (((2 * k + 1 : ℕ) : ℤ) - 1) = 2 * (k : ℤ) := by
      push_cast
      ring
    have ht : Int.tmod (((2 * k + 1 : ℕ) : ℤ) - 1) 2 = 0 := by
      rw [hform]
      first
        | omega
        | (rw [Int.tmod_eq_emod_of_nonneg (show (0 : ℤ) ≤ 2 * (k : ℤ) by omega) (show (0 : ℤ) ≤ (2 : ℤ) by norm_num)]; omega)
        | (rw [Int.tmod_eq_emod_of_nonneg (show (0 : ℤ) ≤ 2 * (k : ℤ) by omega)]; omega)
    simp only [A047239.P4441804081595330938.f1, SequenceMachineLib.memo_apply]
    rw [ht, zpow_zero, Int.ceil_eq_iff]
    norm_num
  have hf_even : ∀ k : ℕ, A047239.P4441804081595330938.f1 (2 * k + 2) = 5 := by
    intro k
    have hform : (((2 * k + 2 : ℕ) : ℤ) - 1) = 2 * (k : ℤ) + 1 := by
      push_cast
      ring
    have ht : Int.tmod (((2 * k + 2 : ℕ) : ℤ) - 1) 2 = 1 := by
      rw [hform]
      first
        | omega
        | (rw [Int.tmod_eq_emod_of_nonneg (show (0 : ℤ) ≤ 2 * (k : ℤ) + 1 by omega) (show (0 : ℤ) ≤ (2 : ℤ) by norm_num)]; omega)
        | (rw [Int.tmod_eq_emod_of_nonneg (show (0 : ℤ) ≤ 2 * (k : ℤ) + 1 by omega)]; omega)
    simp only [A047239.P4441804081595330938.f1, SequenceMachineLib.memo_apply]
    rw [ht, zpow_one, Int.ceil_eq_iff]
    norm_num
  have ha : ∀ m : ℕ, A047239.P4441804081595330938.a m =
      ∑ j ∈ Finset.range (m + 1), A047239.P4441804081595330938.f1 j := by
    intro m
    simp only [A047239.P4441804081595330938.a, SequenceMachineLib.memo_apply]
  have hR : A047239 (n + 1) = (3 * (n : ℤ) - (-1 : ℤ) ^ (n + 1)) := by
    first
      | rfl
      | simp [A047239, A047239.P15037001494177029940.a, SequenceMachineLib.memo_apply]
  have key : ∀ m : ℕ, A047239.P4441804081595330938.a m =
      (3 * (m : ℤ) - (-1 : ℤ) ^ (m + 1)) := by
    intro m
    induction m with
    | zero =>
      rw [ha 0, Finset.sum_range_one, hf0]
      norm_num
    | succ m ih =>
      have ha_succ : A047239.P4441804081595330938.a (m + 1) =
          A047239.P4441804081595330938.a m +
            A047239.P4441804081595330938.f1 (m + 1) := by
        rw [ha (m + 1), ha m]
        exact Finset.sum_range_succ _ _
      rcases Nat.even_or_odd (m + 1) with hev | hodd
      · obtain ⟨k, hk⟩ := hev
        obtain ⟨k', hk'⟩ : ∃ k' : ℕ, k = k' + 1 := ⟨k - 1, by omega⟩
        subst hk'
        have hnf : m + 1 = 2 * k' + 2 := by omega
        have hf : A047239.P4441804081595330938.f1 (m + 1) = 5 := by
          rw [hnf]
          exact hf_even k'
        have hpow1 : (-1 : ℤ) ^ (m + 1) = 1 := by
          rw [hnf, show 2 * k' + 2 = 2 * (k' + 1) by ring, pow_mul,
            show ((-1 : ℤ) ^ 2) = 1 by norm_num, one_pow]
        have hpow2 : (-1 : ℤ) ^ (m + 1 + 1) = -1 := by
          rw [show m + 1 + 1 = 2 * (k' + 1) + 1 by omega, pow_succ, pow_mul,
            show ((-1 : ℤ) ^ 2) = 1 by norm_num, one_pow, one_mul]
        rw [ha_succ, ih, hf, hpow1, hpow2]
        push_cast
        ring
      · obtain ⟨k, hk⟩ := hodd
        have hnf : m + 1 = 2 * k + 1 := hk
        have hf : A047239.P4441804081595330938.f1 (m + 1) = 1 := by
          rw [hnf]
          exact hf_odd k
        have hpow1 : (-1 : ℤ) ^ (m + 1) = -1 := by
          rw [hnf, pow_succ, pow_mul,
            show ((-1 : ℤ) ^ 2) = 1 by norm_num, one_pow, one_mul]
        have hpow2 : (-1 : ℤ) ^ (m + 1 + 1) = 1 := by
          rw [show m + 1 + 1 = 2 * (k + 1) by omega, pow_mul,
            show ((-1 : ℤ) ^ 2) = 1 by norm_num, one_pow]
        rw [ha_succ, ih, hf, hpow1, hpow2]
        push_cast
        ring
  rw [key n, hR]
