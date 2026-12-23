import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[a(n-5)^a(n-2)]` with `a(0)=0, a(1)=2, a(2)=2, a(3)=1, a(4)=1, a(5)=1` -/
theorem A047316.P9089525990435716184.correct : A047316.P9089525990435716184.Spec := by
  have hf0 : A047316.P9089525990435716184.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 2, 2, 1, 1, 1]
      (fun n f1 => f1 (n - 5) ^ f1 (n - 2)) (n := 0) (by simp)
    simpa [A047316.P9089525990435716184.f1] using h
  have hf1 : A047316.P9089525990435716184.f1 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 2, 2, 1, 1, 1]
      (fun n f1 => f1 (n - 5) ^ f1 (n - 2)) (n := 1) (by simp)
    simpa [A047316.P9089525990435716184.f1] using h
  have hf2 : A047316.P9089525990435716184.f1 2 = 2 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 2, 2, 1, 1, 1]
      (fun n f1 => f1 (n - 5) ^ f1 (n - 2)) (n := 2) (by simp)
    simpa [A047316.P9089525990435716184.f1] using h
  have hf3 : A047316.P9089525990435716184.f1 3 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 2, 2, 1, 1, 1]
      (fun n f1 => f1 (n - 5) ^ f1 (n - 2)) (n := 3) (by simp)
    simpa [A047316.P9089525990435716184.f1] using h
  have hf4 : A047316.P9089525990435716184.f1 4 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 2, 2, 1, 1, 1]
      (fun n f1 => f1 (n - 5) ^ f1 (n - 2)) (n := 4) (by simp)
    simpa [A047316.P9089525990435716184.f1] using h
  have hf5 : A047316.P9089525990435716184.f1 5 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 2, 2, 1, 1, 1]
      (fun n f1 => f1 (n - 5) ^ f1 (n - 2)) (n := 5) (by simp)
    simpa [A047316.P9089525990435716184.f1] using h
  have hf_step : ∀ n : ℕ, 6 ≤ n → A047316.P9089525990435716184.f1 n =
      A047316.P9089525990435716184.f1 (n - 5) ^
        A047316.P9089525990435716184.f1 (n - 2) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le (α := ℕ) [0, 2, 2, 1, 1, 1]
      (fun n f1 => f1 (n - 5) ^ f1 (n - 2)) (n := n) (by simp; omega)
    have h5 : n - 5 < n := by omega
    have h2 : n - 2 < n := by omega
    simpa [A047316.P9089525990435716184.f1, h5, h2] using h
  have hf : ∀ n : ℕ, 1 ≤ n → A047316.P9089525990435716184.f1 n =
      if n % 5 = 1 ∨ n % 5 = 2 then 2 else 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n IH =>
      intro hn
      by_cases hlt : n < 6
      · interval_cases n <;> simp [hf1, hf2, hf3, hf4, hf5]
      · push Not at hlt
        rw [hf_step n hlt, IH (n - 5) (by omega) (by omega), IH (n - 2) (by omega) (by omega)]
        have hm : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by
          have h := Nat.mod_lt n (show 0 < 5 by norm_num)
          omega
        rcases hm with h | h | h | h | h
        · rw [show (n - 5) % 5 = 0 by omega, show (n - 2) % 5 = 3 by omega, h]; norm_num
        · rw [show (n - 5) % 5 = 1 by omega, show (n - 2) % 5 = 4 by omega, h]; norm_num
        · rw [show (n - 5) % 5 = 2 by omega, show (n - 2) % 5 = 0 by omega, h]; norm_num
        · rw [show (n - 5) % 5 = 3 by omega, show (n - 2) % 5 = 1 by omega, h]; norm_num
        · rw [show (n - 5) % 5 = 4 by omega, show (n - 2) % 5 = 2 by omega, h]; norm_num
  have hper : ∀ n : ℕ, 6 ≤ n → A047316.P9089525990435716184.f1 n =
      A047316.P9089525990435716184.f1 (n - 5) := by
    intro n hn
    rw [hf n (by omega), hf (n - 5) (by omega), show (n - 5) % 5 = n % 5 by omega]
  have hn0 : ([0, 2, 2, 1, 1, 1] : List ℤ).getD 0 0 = 0 := rfl
  have hn1 : ([0, 2, 2, 1, 1, 1] : List ℤ).getD 1 0 = 2 := rfl
  have hn2 : ([0, 2, 2, 1, 1, 1] : List ℤ).getD 2 0 = 2 := rfl
  have hn3 : ([0, 2, 2, 1, 1, 1] : List ℤ).getD 3 0 = 1 := rfl
  have hn4 : ([0, 2, 2, 1, 1, 1] : List ℤ).getD 4 0 = 1 := rfl
  have hn5 : ([0, 2, 2, 1, 1, 1] : List ℤ).getD 5 0 = 1 := rfl
  have hd1 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 1 0 = -1 := rfl
  have hd2 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 2 0 = 0 := rfl
  have hd3 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 3 0 = 0 := rfl
  have hd4 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 4 0 = 0 := rfl
  have hd5 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 5 0 = -1 := rfl
  have hd6 : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).getD 6 0 = 1 := rfl
  have hdenlen : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).length = 7 := rfl
  have hb0 : SequenceMachineLib.ogf [0, 2, 2, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 0 = 0 := by
    rw [SequenceMachineLib.ogf_zero]
    rfl
  have hb1 : SequenceMachineLib.ogf [0, 2, 2, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 1 = 2 := by
    rw [SequenceMachineLib.ogf_apply]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero, hb0, mul_zero, zero_mul, hn1, hd1] <;> norm_num
  have hb2 : SequenceMachineLib.ogf [0, 2, 2, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 2 = 4 := by
    rw [SequenceMachineLib.ogf_apply]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero, hb0, hb1, mul_zero, zero_mul, hn2, hd1, hd2] <;> norm_num
  have hb3 : SequenceMachineLib.ogf [0, 2, 2, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 3 = 5 := by
    rw [SequenceMachineLib.ogf_apply]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero, hb0, hb1, hb2, mul_zero, zero_mul, hn3, hd1, hd2, hd3] <;> norm_num
  have hb4 : SequenceMachineLib.ogf [0, 2, 2, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 4 = 6 := by
    rw [SequenceMachineLib.ogf_apply]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero, hb0, hb1, hb2, hb3, mul_zero, zero_mul, hn4, hd1, hd2, hd3, hd4] <;> norm_num
  have hb5 : SequenceMachineLib.ogf [0, 2, 2, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 5 = 7 := by
    rw [SequenceMachineLib.ogf_apply]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero, hb0, hb1, hb2, hb3, hb4, mul_zero, zero_mul, hn5, hd1, hd2, hd3, hd4, hd5] <;> norm_num
  have hmain : ∀ n : ℕ, ((∑ j ∈ Finset.range (n + 1),
      A047316.P9089525990435716184.f1 j : ℕ) : ℤ) =
      SequenceMachineLib.ogf [0, 2, 2, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n IH =>
      by_cases hlt : n < 6
      · interval_cases n <;> simp [Finset.sum_range_succ, hf0, hf1, hf2, hf3, hf4, hf5,
          hb0, hb1, hb2, hb3, hb4, hb5]
      · push Not at hlt
        have hrecB : SequenceMachineLib.ogf [0, 2, 2, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] n =
            SequenceMachineLib.ogf [0, 2, 2, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] (n - 1) +
              SequenceMachineLib.ogf [0, 2, 2, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] (n - 5) -
                SequenceMachineLib.ogf [0, 2, 2, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] (n - 6) := by
          have h := SequenceMachineLib.ogf_eq_lags [0, 2, 2, 1, 1, 1]
            [1, -1, 0, 0, 0, -1, 1] n
            (by have hlen : ([0, 2, 2, 1, 1, 1] : List ℤ).length = 6 := rfl; omega)
            (by have hlen : ([1, -1, 0, 0, 0, -1, 1] : List ℤ).length = 7 := rfl; omega)
          simp [hdenlen, Finset.sum_range_succ, hd1, hd2, hd3, hd4, hd5, hd6] at h
          linarith [h]
        have IH1 := IH (n - 1) (by omega)
        have IH5 := IH (n - 5) (by omega)
        have IH6 := IH (n - 6) (by omega)
        have hSn : ((∑ j ∈ Finset.range (n + 1),
            A047316.P9089525990435716184.f1 j : ℕ) : ℤ) =
            ((∑ j ∈ Finset.range ((n - 1) + 1),
              A047316.P9089525990435716184.f1 j : ℕ) : ℤ) +
              (A047316.P9089525990435716184.f1 n : ℤ) := by
          have e : n + 1 = ((n - 1) + 1) + 1 := by omega
          rw [e, Finset.sum_range_succ, Nat.cast_add, show (n - 1) + 1 = n by omega]
        have hS5 : ((∑ j ∈ Finset.range ((n - 5) + 1),
            A047316.P9089525990435716184.f1 j : ℕ) : ℤ) =
            ((∑ j ∈ Finset.range ((n - 6) + 1),
              A047316.P9089525990435716184.f1 j : ℕ) : ℤ) +
              (A047316.P9089525990435716184.f1 (n - 5) : ℤ) := by
          have e : (n - 5) + 1 = ((n - 6) + 1) + 1 := by omega
          rw [e, Finset.sum_range_succ, Nat.cast_add, show (n - 6) + 1 = n - 5 by omega]
        have hperZ : (A047316.P9089525990435716184.f1 n : ℤ) =
            (A047316.P9089525990435716184.f1 (n - 5) : ℤ) := by
          exact_mod_cast hper n hlt
        linarith [hSn, hS5, IH1, IH5, IH6, hrecB, hperZ]
  intro n
  simpa only [A047316.P9089525990435716184.a, A047316,
    A047316.P10320612692205538692.a, SequenceMachineLib.memo_apply,
    Nat.add_sub_cancel] using hmain n
