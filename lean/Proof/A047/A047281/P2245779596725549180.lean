import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `ogf((3x+3x^2+x^3)/(1-x-x^3+x^4))` -/
theorem A047281.P2245779596725549180.correct : A047281.P2245779596725549180.Spec := by
  have hL0 : SequenceMachineLib.ogf [0, 3, 3, 1] [1, -1, 0, -1, 1] 0 = 0 := by
    simp [SequenceMachineLib.ogf_zero]
  have hL1 : SequenceMachineLib.ogf [0, 3, 3, 1] [1, -1, 0, -1, 1] 1 = 3 := by
    rw [SequenceMachineLib.ogf_apply, Finset.sum_range_one, hL0]
    show (3 : ℤ) - (-1 : ℤ) * 0 = 3
    norm_num
  have hL2 : SequenceMachineLib.ogf [0, 3, 3, 1] [1, -1, 0, -1, 1] 2 = 6 := by
    rw [SequenceMachineLib.ogf_apply, Finset.sum_range_succ, Finset.sum_range_one, hL0, hL1]
    show (3 : ℤ) - (0 * 0 + (-1 : ℤ) * 3) = 6
    norm_num
  have hL3 : SequenceMachineLib.ogf [0, 3, 3, 1] [1, -1, 0, -1, 1] 3 = 7 := by
    rw [SequenceMachineLib.ogf_apply, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, hL0, hL1, hL2]
    show (1 : ℤ) - ((-1 : ℤ) * 0 + 0 * 3 + (-1 : ℤ) * 6) = 7
    norm_num
  have hLrec : ∀ n, 4 ≤ n → SequenceMachineLib.ogf [0, 3, 3, 1] [1, -1, 0, -1, 1] n =
      SequenceMachineLib.ogf [0, 3, 3, 1] [1, -1, 0, -1, 1] (n - 1) +
      SequenceMachineLib.ogf [0, 3, 3, 1] [1, -1, 0, -1, 1] (n - 3) -
      SequenceMachineLib.ogf [0, 3, 3, 1] [1, -1, 0, -1, 1] (n - 4) := by
    intro n hn
    have hlen1 : ([0, 3, 3, 1] : List ℤ).length ≤ n := hn
    have hlen2 : ([1, -1, 0, -1, 1] : List ℤ).length ≤ n + 1 := by
      show 5 ≤ n + 1
      omega
    have h := SequenceMachineLib.ogf_eq_lags [0, 3, 3, 1] [1, -1, 0, -1, 1] n hlen1 hlen2
    rw [h]
    simp [Finset.sum_range_succ] <;> ring
  have hMain : ∀ n, SequenceMachineLib.ogf [0, 3, 3, 1] [1, -1, 0, -1, 1] n =
      ((7 * (n / 3) + 3 * (n % 3) : ℕ) : ℤ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 4
      · interval_cases n
        · rw [hL0]; norm_num
        · rw [hL1]; norm_num
        · rw [hL2]; norm_num
        · rw [hL3]; norm_num
      · push Not at hn
        rw [hLrec n hn, ih (n - 1) (by omega), ih (n - 3) (by omega), ih (n - 4) (by omega)]
        push_cast
        omega
  have hfloor : ∀ n : ℕ, ⌊(n : ℚ) / 3⌋ = ((n / 3 : ℕ) : ℤ) := by
    intro n
    rw [Int.floor_eq_iff]
    constructor
    · have h1 : n / 3 * 3 ≤ n := by omega
      have h1q : (((n / 3 : ℕ) : ℤ) : ℚ) * 3 ≤ (n : ℚ) := by exact_mod_cast h1
      linarith [h1q]
    · have h2 : n < (n / 3 + 1) * 3 := by omega
      have h2q : (n : ℚ) < ((((n / 3 : ℕ) : ℤ) : ℚ) + 1) * 3 := by exact_mod_cast h2
      linarith [h2q]
  show ∀ n, P2245779596725549180.a n = A047281 (n + 1)
  intro n
  show SequenceMachineLib.ogf [0, 3, 3, 1] [1, -1, 0, -1, 1] n =
    3 * (n : ℤ) - 2 * ⌊(n : ℚ) / 3⌋
  rw [hMain n, hfloor n]
  push_cast
  omega
