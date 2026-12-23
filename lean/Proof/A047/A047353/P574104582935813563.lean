import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[ceil(6^((n-1)%2))]` -/
theorem A047353.P574104582935813563.correct : A047353.P574104582935813563.Spec := by
  have hceil6 : ⌈(6 : ℚ)⌉ = 6 := by
    rw [Int.ceil_eq_iff]
    constructor <;> norm_num
  have hceilneg : ⌈(6 : ℚ) ^ (-1 : ℤ)⌉ = 1 := by
    rw [Int.ceil_eq_iff]
    constructor <;> norm_num
  have hceilinv : ⌈(6 : ℚ)⁻¹⌉ = 1 := by
    rw [Int.ceil_eq_iff]
    constructor <;> norm_num
  have hf1succ : ∀ k : ℕ, P574104582935813563.f1 (k + 1) =
      if k % 2 = 0 then 1 else 6 := by
    intro k
    have ht : Int.tmod (((k + 1 : ℕ) : ℤ) - 1) 2 = ((k % 2 : ℕ) : ℤ) := by
      have hcast : (((k + 1 : ℕ) : ℤ) - 1) = (k : ℤ) := by
        push_cast
        ring
      rw [hcast]
      first
      | exact (Int.ofNat_tmod k 2).symm
      | exact Int.ofNat_tmod k 2
      | simpa using (Int.ofNat_tmod k 2).symm
      | simpa using (Int.ofNat_tmod k 2)
    rcases Nat.mod_two_eq_zero_or_one k with hk | hk
    · simp [P574104582935813563.f1, ht, hk, hceil6]
      have hcast : (((k + 1 : ℕ) : ℤ) - 1) = (k : ℤ) := by
        push_cast
        ring
      have ht' : Int.tmod (k : ℤ) 2 = 0 := by
        rw [hcast] at ht
        rw [ht, hk]
        norm_num
      rw [ht']
      simp
    · simp [P574104582935813563.f1, ht, hk, hceil6]
      have hcast : (((k + 1 : ℕ) : ℤ) - 1) = (k : ℤ) := by
        push_cast
        ring
      have ht' : Int.tmod (k : ℤ) 2 = 1 := by
        rw [hcast] at ht
        rw [ht, hk]
        norm_num
      rw [ht']
      simp [hceil6]
  have hf0 : P574104582935813563.f1 0 = 1 := by
    have ht : Int.tmod (((0 : ℕ) : ℤ) - 1) 2 = -1 := by decide
    simp [P574104582935813563.f1, ht, hceilneg, hceilinv]
  have hf1v : P574104582935813563.f1 1 = 1 := by
    have h := hf1succ 0
    simpa using h
  have hf2v : P574104582935813563.f1 2 = 6 := by
    have h := hf1succ 1
    simpa using h
  have hnum0 : ([1, 1, 5] : List ℤ).getD 0 0 = 1 := by decide
  have hnum1 : ([1, 1, 5] : List ℤ).getD 1 0 = 1 := by decide
  have hnum2 : ([1, 1, 5] : List ℤ).getD 2 0 = 5 := by decide
  have hden1 : ([1, -1, -1, 1] : List ℤ).getD 1 0 = -1 := by decide
  have hden2 : ([1, -1, -1, 1] : List ℤ).getD 2 0 = -1 := by decide
  have hden3 : ([1, -1, -1, 1] : List ℤ).getD 3 0 = 1 := by decide
  have hb0 : SequenceMachineLib.ogf [1, 1, 5] [1, -1, -1, 1] 0 = 1 := by
    rw [SequenceMachineLib.ogf_zero]
    exact hnum0
  have hb1 : SequenceMachineLib.ogf [1, 1, 5] [1, -1, -1, 1] 1 = 2 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hnum1, hden1, hb0]
  have hb2 : SequenceMachineLib.ogf [1, 1, 5] [1, -1, -1, 1] 2 = 8 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hnum2, hden1, hden2, hb0, hb1]
  have ha_succ : ∀ m : ℕ, P574104582935813563.a (m + 1) =
      P574104582935813563.a m + P574104582935813563.f1 (m + 1) := by
    intro m
    simp [P574104582935813563.a, Finset.sum_range_succ]
  have htarget : ∀ n : ℕ, A047353 (n + 1) =
      SequenceMachineLib.ogf [1, 1, 5] [1, -1, -1, 1] n := by
    intro n
    simp [A047353, A047353.P5294967229745442520.a]
  have hrec : ∀ k : ℕ, SequenceMachineLib.ogf [1, 1, 5] [1, -1, -1, 1] (k + 3) =
      SequenceMachineLib.ogf [1, 1, 5] [1, -1, -1, 1] (k + 2) +
      SequenceMachineLib.ogf [1, 1, 5] [1, -1, -1, 1] (k + 1) -
      SequenceMachineLib.ogf [1, 1, 5] [1, -1, -1, 1] k := by
    intro k
    have hdlen : ([1, -1, -1, 1] : List ℤ).length = 4 := rfl
    have h := SequenceMachineLib.ogf_eq_lags [1, 1, 5] [1, -1, -1, 1] (k + 3)
      (by
        have hlen : ([1, 1, 5] : List ℤ).length = 3 := rfl
        omega)
      (by omega)
    have e1 : k + 3 - 1 = k + 2 := by omega
    have e2 : k + 3 - 2 = k + 1 := by omega
    have e3 : k + 3 - 3 = k := by omega
    simp [hdlen, Finset.sum_range_succ, hden1, hden2, hden3, e1, e2, e3] at h
    linarith [h]
  intro n
  induction n using Nat.strong_induction_on
  rename_i n ih
  rw [htarget n]
  by_cases hn : n < 3
  · interval_cases n <;> simp [P574104582935813563.a, Finset.sum_range_succ,
      hf0, hf1v, hf2v, hb0, hb1, hb2]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 3 := ⟨n - 3, by omega⟩
    have ih0 : P574104582935813563.a k =
        SequenceMachineLib.ogf [1, 1, 5] [1, -1, -1, 1] k := by
      have h := ih k (by omega)
      rwa [htarget k] at h
    have ih1 : P574104582935813563.a (k + 1) =
        SequenceMachineLib.ogf [1, 1, 5] [1, -1, -1, 1] (k + 1) := by
      have h := ih (k + 1) (by omega)
      rwa [htarget (k + 1)] at h
    have ih2 : P574104582935813563.a (k + 2) =
        SequenceMachineLib.ogf [1, 1, 5] [1, -1, -1, 1] (k + 2) := by
      have h := ih (k + 2) (by omega)
      rwa [htarget (k + 2)] at h
    have hfper : P574104582935813563.f1 (k + 3) =
        P574104582935813563.f1 (k + 1) := by
      have hmod : (k + 2) % 2 = k % 2 := by omega
      have h1 := hf1succ (k + 2)
      rw [hmod] at h1
      simpa using h1.trans (hf1succ k).symm
    have hA1 : P574104582935813563.a (k + 1) =
        P574104582935813563.a k + P574104582935813563.f1 (k + 1) :=
      ha_succ k
    have hA2 : P574104582935813563.a (k + 2) =
        P574104582935813563.a (k + 1) + P574104582935813563.f1 (k + 2) :=
      ha_succ (k + 1)
    have hA3 : P574104582935813563.a (k + 3) =
        P574104582935813563.a (k + 2) + P574104582935813563.f1 (k + 3) :=
      ha_succ (k + 2)
    have hr := hrec k
    linarith [hA1, hA2, hA3, hfper, ih0, ih1, ih2, hr]
