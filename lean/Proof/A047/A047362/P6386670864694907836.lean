import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[A010121(n)]` -/
theorem A047362.P6386670864694907836.correct : A047362.P6386670864694907836.Spec := by
  show ∀ n : ℕ, P6386670864694907836.a n = A047362 (n + 1)
  have hfloor : ∀ k : ℕ, ⌊(k : ℚ) / 4⌋ = ((k / 4 : ℕ) : ℤ) := by
    intro k
    rw [Int.floor_eq_iff]
    have h1 : 4 * (k / 4) ≤ k := by omega
    have h2 : k < 4 * (k / 4 + 1) := by omega
    have h1q : (4 : ℚ) * (((k / 4 : ℕ) : ℤ) : ℚ) ≤ (k : ℚ) := by
      exact_mod_cast h1
    have h2q : (k : ℚ) < (4 : ℚ) * ((((k / 4 : ℕ) : ℤ) : ℚ) + 1) := by
      exact_mod_cast h2
    constructor <;> linarith
  have hb_step : ∀ m : ℕ, 5 ≤ m →
      A010121.P12688679297124374582.a m =
        A010121.P12688679297124374582.a (m - 4) := by
    intro m hm
    unfold A010121.P12688679297124374582.a
    rw [SequenceMachineLib.rec_of_le _ _ (by simpa using hm)]
    simp [show m - 4 < m by omega]
  have hc_step : ∀ m : ℕ, 5 ≤ m →
      A047362.P986576239208204357.a m =
        A047362.P986576239208204357.a (m - 1) +
          A047362.P986576239208204357.a (m - 4) -
          A047362.P986576239208204357.a (m - 5) := by
    intro m hm
    unfold A047362.P986576239208204357.a
    simp only [SequenceMachineLib.memo_apply, hfloor]
    have e1 : (((m - 1 : ℕ)) : ℤ) = (m : ℤ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ m)]
      simp
    have e4 : (((m - 4 : ℕ)) : ℤ) = (m : ℤ) - 4 := by
      rw [Nat.cast_sub (by omega : 4 ≤ m)]
      simp
    have e5 : (((m - 5 : ℕ)) : ℤ) = (m : ℤ) - 5 := by
      rw [Nat.cast_sub (by omega : 5 ≤ m)]
      simp
    rw [e1, e4, e5]
    omega
  have hb0 : A010121.P12688679297124374582.a 0 = 2 := by
    unfold A010121.P12688679297124374582.a
    rw [SequenceMachineLib.rec_of_lt _ _ (by decide)]
    decide
  have hb1 : A010121.P12688679297124374582.a 1 = 1 := by
    unfold A010121.P12688679297124374582.a
    rw [SequenceMachineLib.rec_of_lt _ _ (by decide)]
    decide
  have hb2 : A010121.P12688679297124374582.a 2 = 1 := by
    unfold A010121.P12688679297124374582.a
    rw [SequenceMachineLib.rec_of_lt _ _ (by decide)]
    decide
  have hb3 : A010121.P12688679297124374582.a 3 = 1 := by
    unfold A010121.P12688679297124374582.a
    rw [SequenceMachineLib.rec_of_lt _ _ (by decide)]
    decide
  have hb4 : A010121.P12688679297124374582.a 4 = 4 := by
    unfold A010121.P12688679297124374582.a
    rw [SequenceMachineLib.rec_of_lt _ _ (by decide)]
    decide
  have hc0 : A047362.P986576239208204357.a 0 = 2 := by
    unfold A047362.P986576239208204357.a
    simp only [SequenceMachineLib.memo_apply, hfloor]
    norm_num
  have hc1 : A047362.P986576239208204357.a 1 = 3 := by
    unfold A047362.P986576239208204357.a
    simp only [SequenceMachineLib.memo_apply, hfloor]
    norm_num
  have hc2 : A047362.P986576239208204357.a 2 = 4 := by
    unfold A047362.P986576239208204357.a
    simp only [SequenceMachineLib.memo_apply, hfloor]
    norm_num
  have hc3 : A047362.P986576239208204357.a 3 = 5 := by
    unfold A047362.P986576239208204357.a
    simp only [SequenceMachineLib.memo_apply, hfloor]
    norm_num
  have hc4 : A047362.P986576239208204357.a 4 = 9 := by
    unfold A047362.P986576239208204357.a
    simp only [SequenceMachineLib.memo_apply, hfloor]
    norm_num
  have hf0 : P6386670864694907836.f1 0 = 2 := by
    norm_num [P6386670864694907836.f1, A010121, hb0]
  have hf1 : P6386670864694907836.f1 1 = 1 := by
    norm_num [P6386670864694907836.f1, A010121, hb1]
  have hf2 : P6386670864694907836.f1 2 = 1 := by
    norm_num [P6386670864694907836.f1, A010121, hb2]
  have hf3 : P6386670864694907836.f1 3 = 1 := by
    norm_num [P6386670864694907836.f1, A010121, hb3]
  have hf4 : P6386670864694907836.f1 4 = 4 := by
    norm_num [P6386670864694907836.f1, A010121, hb4]
  have ha_eq : ∀ k : ℕ, P6386670864694907836.a k =
      ∑ j ∈ Finset.range (k + 1), P6386670864694907836.f1 j := by
    intro k
    simp [P6386670864694907836.a]
  have hdiff : ∀ k : ℕ, 1 ≤ k →
      P6386670864694907836.a k =
        P6386670864694907836.a (k - 1) + P6386670864694907836.f1 k := by
    intro k hk
    rw [ha_eq k, ha_eq (k - 1), show k - 1 + 1 = k by omega, Finset.sum_range_succ]
  have key : ∀ n : ℕ, P6386670864694907836.a n =
      A047362.P986576239208204357.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n IH =>
      by_cases hn : n < 5
      · interval_cases n <;> rw [ha_eq] <;>
          norm_num [Finset.sum_range_succ, hf0, hf1, hf2, hf3, hf4, hc0, hc1, hc2, hc3, hc4]
      · have ih1 := IH (n - 1) (by omega)
        have ih4 := IH (n - 4) (by omega)
        have ih5 := IH (n - 5) (by omega)
        have hd_n := hdiff n (by omega)
        have hd_4 := hdiff (n - 4) (by omega)
        rw [show n - 4 - 1 = n - 5 by omega] at hd_4
        have hf_eq : P6386670864694907836.f1 n = P6386670864694907836.f1 (n - 4) := by
          unfold P6386670864694907836.f1 A010121
          simp only [SequenceMachineLib.memo_apply]
          rw [hb_step n (by omega)]
        rw [hc_step n (by omega), ← ih1, ← ih4, ← ih5, hd_n, hd_4, hf_eq]
        ring
  intro n
  have h := key n
  unfold A047362
  simpa using h
