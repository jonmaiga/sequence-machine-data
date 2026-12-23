import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `abs(4-A047374(n+1))` -/
theorem A047274.P11434406821024049456.correct : A047274.P11434406821024049456.Spec := by
  intro n
  have h0 : SequenceMachineLib.ogf [4, 1, 2] [1, -1, -1, 1] 0 = 4 := by
    rw [SequenceMachineLib.ogf_zero]
    decide
  have h1 : SequenceMachineLib.ogf [4, 1, 2] [1, -1, -1, 1] 1 = 5 := by
    rw [SequenceMachineLib.ogf_apply]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero]
    rw [h0]
    decide
  have h2 : SequenceMachineLib.ogf [4, 1, 2] [1, -1, -1, 1] 2 = 11 := by
    rw [SequenceMachineLib.ogf_apply]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero]
    rw [h1, h0]
    decide
  have hc : ∀ m : ℕ, SequenceMachineLib.ogf [4, 1, 2] [1, -1, -1, 1] m =
      4 + 7 * ((m / 2 : ℕ) : ℤ) + ((m % 2 : ℕ) : ℤ) := by
    intro m
    induction m using Nat.strong_induction_on
    rename_i m ih
    by_cases hm : m < 3
    · interval_cases m
      · rw [h0]; norm_num
      · rw [h1]; norm_num
      · rw [h2]; norm_num
    · have hm3 : 3 ≤ m := by omega
      have hrec : SequenceMachineLib.ogf [4, 1, 2] [1, -1, -1, 1] m =
          SequenceMachineLib.ogf [4, 1, 2] [1, -1, -1, 1] (m - 1) +
          SequenceMachineLib.ogf [4, 1, 2] [1, -1, -1, 1] (m - 2) -
          SequenceMachineLib.ogf [4, 1, 2] [1, -1, -1, 1] (m - 3) := by
        rw [SequenceMachineLib.ogf_eq_lags [4, 1, 2] [1, -1, -1, 1] m
          (by show 3 ≤ m; omega) (by show 4 ≤ m + 1; omega)]
        simp [Finset.sum_range_succ] <;> ring
      rw [hrec, ih (m - 1) (by omega), ih (m - 2) (by omega), ih (m - 3) (by omega)]
      omega
  have hb_rec : ∀ m : ℕ, 1 ≤ m →
      SequenceMachineLib.rec [0] (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 13) m =
      7 * ((m : ℤ) + 1) -
        SequenceMachineLib.rec [0] (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 13) (m - 1) - 13 := by
    intro m hm
    have hlen : ([0] : List ℤ).length ≤ m := by simpa using hm
    have hlt : m - 1 < m := by omega
    rw [SequenceMachineLib.rec_of_le _ _ hlen]
    dsimp only
    rw [if_pos hlt]
  have hb : ∀ m : ℕ,
      SequenceMachineLib.rec [0] (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 13) m =
      7 * ((m / 2 : ℕ) : ℤ) + ((m % 2 : ℕ) : ℤ) := by
    intro m
    induction m using Nat.strong_induction_on
    rename_i m ih
    by_cases hm : m = 0
    · subst hm
      have h0' : (0 : ℕ) < ([0] : List ℤ).length := by decide
      rw [SequenceMachineLib.rec_of_lt _ _ h0']
      simp
    · have hm1 : 1 ≤ m := by omega
      rw [hb_rec m hm1, ih (m - 1) (by omega)]
      omega
  have e374 : A047374 (n + 1) = 4 + 7 * ((n / 2 : ℕ) : ℤ) + ((n % 2 : ℕ) : ℤ) := by
    simp only [A047374, A047374.P4917687810506494208.a,
      SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
    exact hc n
  have e274 : A047274 (n + 1) = 7 * ((n / 2 : ℕ) : ℤ) + ((n % 2 : ℕ) : ℤ) := by
    simp only [A047274, A047274.P7752692210425031981.a, Nat.add_sub_cancel]
    exact hb n
  simp only [A047274.P11434406821024049456.a, SequenceMachineLib.memo_apply]
  rw [e374, e274]
  have hnn : (0 : ℤ) ≤ 7 * ((n / 2 : ℕ) : ℤ) + ((n % 2 : ℕ) : ℤ) := by positivity
  have habs : (4 : ℤ) - (4 + 7 * ((n / 2 : ℕ) : ℤ) + ((n % 2 : ℕ) : ℤ)) =
      -(7 * ((n / 2 : ℕ) : ℤ) + ((n % 2 : ℕ) : ℤ)) := by ring
  rw [habs, abs_neg, abs_of_nonneg hnn]
