import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `2*round(n/5)+n` -/
theorem A047326.P13475539557418872456.correct : A047326.P13475539557418872456.Spec := by
  intro n
  unfold A047326.P13475539557418872456.a A047326 A047326.P10885686397017012037.a
  simp only [SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  have hb : ∀ m : ℕ, 2 * SequenceMachineLib.roundAway ((m : ℚ) / 5) + (m : ℤ) = 7 * ((m / 5 : ℕ) : ℤ) + ((m % 5 : ℕ) : ℤ) + 2 * (((m % 5 + 2) / 5 : ℕ) : ℤ) := by
    intro m
    obtain ⟨k, r, hr, hm⟩ : ∃ k r, r < 5 ∧ m = 5 * k + r := ⟨m / 5, m % 5, Nat.mod_lt _ (by norm_num), by omega⟩
    have hk : m / 5 = k := by omega
    have hrm : m % 5 = r := by omega
    have hmQ : (m : ℚ) = 5 * (k : ℚ) + (r : ℚ) := by exact_mod_cast hm
    have hmZ : (m : ℤ) = 5 * (k : ℤ) + (r : ℤ) := by exact_mod_cast hm
    have hfloor : ⌊(m : ℚ) / 5 + 1 / 2⌋ = (k : ℤ) + (((r + 2) / 5 : ℕ) : ℤ) := by
      interval_cases r <;> rw [Int.floor_eq_iff] <;> refine ⟨?_, ?_⟩ <;> rw [hmQ] <;> push_cast <;> norm_num <;> linarith
    unfold SequenceMachineLib.roundAway
    rw [if_pos (by positivity), hfloor, hk, hrm, hmZ]
    push_cast
    ring
  have hnum0 : ([0, 1, 1, 3, 1, 1] : List ℤ).getD 0 0 = 0 := rfl
  have hnum1 : ([0, 1, 1, 3, 1, 1] : List ℤ).getD 1 0 = 1 := rfl
  have hnum2 : ([0, 1, 1, 3, 1, 1] : List ℤ).getD 2 0 = 1 := rfl
  have hnum3 : ([0, 1, 1, 3, 1, 1] : List ℤ).getD 3 0 = 3 := rfl
  have hnum4 : ([0, 1, 1, 3, 1, 1] : List ℤ).getD 4 0 = 1 := rfl
  have hnum5 : ([0, 1, 1, 3, 1, 1] : List ℤ).getD 5 0 = 1 := rfl
  have hden1 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 1 0 = -1 := rfl
  have hden2 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 2 0 = 0 := rfl
  have hden3 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 3 0 = 0 := rfl
  have hden4 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 4 0 = 0 := rfl
  have hden5 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 5 0 = -1 := rfl
  have hden6 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 6 0 = 1 := rfl
  have hg0 : SequenceMachineLib.ogf [0, 1, 1, 3, 1, 1] [1, -1, 0, 0, 0, -1, 1] 0 = 0 := by rw [SequenceMachineLib.ogf_apply]; norm_num [hnum0]
  have hg1 : SequenceMachineLib.ogf [0, 1, 1, 3, 1, 1] [1, -1, 0, 0, 0, -1, 1] 1 = 1 := by rw [SequenceMachineLib.ogf_apply]; norm_num [Finset.sum_range_succ, hnum1, hden1, hg0]
  have hg2 : SequenceMachineLib.ogf [0, 1, 1, 3, 1, 1] [1, -1, 0, 0, 0, -1, 1] 2 = 2 := by rw [SequenceMachineLib.ogf_apply]; norm_num [Finset.sum_range_succ, hnum2, hden1, hden2, hg0, hg1]
  have hg3 : SequenceMachineLib.ogf [0, 1, 1, 3, 1, 1] [1, -1, 0, 0, 0, -1, 1] 3 = 5 := by rw [SequenceMachineLib.ogf_apply]; norm_num [Finset.sum_range_succ, hnum3, hden1, hden2, hden3, hg0, hg1, hg2]
  have hg4 : SequenceMachineLib.ogf [0, 1, 1, 3, 1, 1] [1, -1, 0, 0, 0, -1, 1] 4 = 6 := by rw [SequenceMachineLib.ogf_apply]; norm_num [Finset.sum_range_succ, hnum4, hden1, hden2, hden3, hden4, hg0, hg1, hg2, hg3]
  have hg5 : SequenceMachineLib.ogf [0, 1, 1, 3, 1, 1] [1, -1, 0, 0, 0, -1, 1] 5 = 7 := by rw [SequenceMachineLib.ogf_apply]; norm_num [Finset.sum_range_succ, hnum5, hden1, hden2, hden3, hden4, hden5, hg0, hg1, hg2, hg3, hg4]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn6 : n < 6
    · interval_cases n <;> simp only [hg0, hg1, hg2, hg3, hg4, hg5] <;> rw [hb] <;> norm_num
    · have hn6' : 6 ≤ n := by omega
      have hrec : SequenceMachineLib.ogf [0, 1, 1, 3, 1, 1] [1, -1, 0, 0, 0, -1, 1] n = SequenceMachineLib.ogf [0, 1, 1, 3, 1, 1] [1, -1, 0, 0, 0, -1, 1] (n - 1) + SequenceMachineLib.ogf [0, 1, 1, 3, 1, 1] [1, -1, 0, 0, 0, -1, 1] (n - 5) - SequenceMachineLib.ogf [0, 1, 1, 3, 1, 1] [1, -1, 0, 0, 0, -1, 1] (n - 6) := by
        rw [SequenceMachineLib.ogf_eq_lags [0, 1, 1, 3, 1, 1] [1, -1, 0, 0, 0, -1, 1] n (by show 6 ≤ n; omega) (by show 7 ≤ n + 1; omega)]; norm_num [Finset.sum_range_succ, hden1, hden2, hden3, hden4, hden5, hden6] <;> ring
      rw [hrec, ← ih (n - 1) (by omega), ← ih (n - 5) (by omega), ← ih (n - 6) (by omega), hb n, hb (n - 1), hb (n - 5), hb (n - 6)]
      obtain ⟨k, r, hr, hn_eq⟩ : ∃ k r, r < 5 ∧ n = 5 * k + r := ⟨n / 5, n % 5, Nat.mod_lt _ (by norm_num), by omega⟩
      subst hn_eq
      interval_cases r <;> omega
