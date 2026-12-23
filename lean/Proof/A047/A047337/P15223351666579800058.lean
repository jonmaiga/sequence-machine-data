import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `ogf((x+x^2+x^3+x^4+3x^5)/(1-x-x^5+x^6))` -/
theorem A047337.P15223351666579800058.correct : A047337.P15223351666579800058.Spec := by
  have hC : ∀ n : ℕ, ⌊(7 : ℚ) / 6 * (⌊(6 * (n : ℚ)) / 5⌋ : ℚ)⌋ = 7 * ((n / 5 : ℕ) : ℤ) + ((n % 5 : ℕ) : ℤ) := by
    intro n
    have hr : n % 5 < 5 := Nat.mod_lt _ (by norm_num)
    have hnat : n = 5 * (n / 5) + n % 5 := by omega
    set q := n / 5 with hq
    set r := n % 5 with hrdef
    have hnq : (n : ℚ) = 5 * (q : ℚ) + (r : ℚ) := by
      exact_mod_cast hnat
    have hrq : (r : ℚ) < 5 := by exact_mod_cast hr
    have hq0 : (0 : ℚ) ≤ (q : ℚ) := by positivity
    have hr0 : (0 : ℚ) ≤ (r : ℚ) := by positivity
    have hinner : ⌊(6 * (n : ℚ)) / 5⌋ = 6 * (q : ℤ) + (r : ℤ) := by
      rw [Int.floor_eq_iff, hnq]
      constructor <;> push_cast <;> linarith
    rw [hinner, Int.floor_eq_iff]
    constructor <;> push_cast <;> linarith
  have hL0 : SequenceMachineLib.ogf [0, 1, 1, 1, 1, 3] [1, -1, 0, 0, 0, -1, 1] 0 = 0 := by
    simp [SequenceMachineLib.ogf_zero]
  have hL1 : SequenceMachineLib.ogf [0, 1, 1, 1, 1, 3] [1, -1, 0, 0, 0, -1, 1] 1 = 1 := by
    rw [SequenceMachineLib.ogf_apply, Finset.sum_range_one, hL0]
    show (1 : ℤ) - (-1 : ℤ) * 0 = 1
    norm_num
  have hL2 : SequenceMachineLib.ogf [0, 1, 1, 1, 1, 3] [1, -1, 0, 0, 0, -1, 1] 2 = 2 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hL0, hL1] <;> norm_num
  have hL3 : SequenceMachineLib.ogf [0, 1, 1, 1, 1, 3] [1, -1, 0, 0, 0, -1, 1] 3 = 3 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hL0, hL1, hL2] <;> norm_num
  have hL4 : SequenceMachineLib.ogf [0, 1, 1, 1, 1, 3] [1, -1, 0, 0, 0, -1, 1] 4 = 4 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hL0, hL1, hL2, hL3] <;> norm_num
  have hL5 : SequenceMachineLib.ogf [0, 1, 1, 1, 1, 3] [1, -1, 0, 0, 0, -1, 1] 5 = 7 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hL0, hL1, hL2, hL3, hL4] <;> norm_num
  have hLrec : ∀ n, 6 ≤ n → SequenceMachineLib.ogf [0, 1, 1, 1, 1, 3] [1, -1, 0, 0, 0, -1, 1] n = SequenceMachineLib.ogf [0, 1, 1, 1, 1, 3] [1, -1, 0, 0, 0, -1, 1] (n - 1) + SequenceMachineLib.ogf [0, 1, 1, 1, 1, 3] [1, -1, 0, 0, 0, -1, 1] (n - 5) - SequenceMachineLib.ogf [0, 1, 1, 1, 1, 3] [1, -1, 0, 0, 0, -1, 1] (n - 6) := by
    intro n hn
    have hlen1 : ([0, 1, 1, 1, 1, 3] : List ℤ).length ≤ n := by
      show 6 ≤ n
      omega
    have hlen2 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).length ≤ n + 1 := by
      show 7 ≤ n + 1
      omega
    have h := SequenceMachineLib.ogf_eq_lags [0, 1, 1, 1, 1, 3] [1, -1, 0, 0, 0, -1, 1] n hlen1 hlen2
    rw [h]
    simp [Finset.sum_range_succ] <;> ring
  have hMainC : ∀ n, SequenceMachineLib.ogf [0, 1, 1, 1, 1, 3] [1, -1, 0, 0, 0, -1, 1] n = 7 * ((n / 5 : ℕ) : ℤ) + ((n % 5 : ℕ) : ℤ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 6
      · interval_cases n
        · rw [hL0]
          norm_num
        · rw [hL1]
          norm_num
        · rw [hL2]
          norm_num
        · rw [hL3]
          norm_num
        · rw [hL4]
          norm_num
        · rw [hL5]
          norm_num
      · have hn6 : 6 ≤ n := by omega
        rw [hLrec n hn6, ih (n - 1) (by omega), ih (n - 5) (by omega), ih (n - 6) (by omega)]
        omega
  show ∀ n, P15223351666579800058.a n = A047337 (n + 1)
  intro n
  show SequenceMachineLib.ogf [0, 1, 1, 1, 1, 3] [1, -1, 0, 0, 0, -1, 1] n = A047337 (n + 1)
  rw [hMainC n]
  unfold A047337 A047337.P7049335754857642427.a
  simp only [SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  exact (hC n).symm
