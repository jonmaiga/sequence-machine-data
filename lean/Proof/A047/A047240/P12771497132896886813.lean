import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[4/(5-a(n-3))]` with `a(0)=0, a(1)=1, a(2)=1, a(3)=4` -/
theorem A047240.P12771497132896886813.correct : A047240.P12771497132896886813.Spec := by
  intro n
  have hf0 : P12771497132896886813.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 1, 4] : List ℚ)
      (fun t g => 4 / (5 - g (t - 3))) (n := 0) (by norm_num)
    simpa [P12771497132896886813.f1] using h
  have hf1 : P12771497132896886813.f1 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 1, 4] : List ℚ)
      (fun t g => 4 / (5 - g (t - 3))) (n := 1) (by norm_num)
    simpa [P12771497132896886813.f1] using h
  have hf2 : P12771497132896886813.f1 2 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 1, 4] : List ℚ)
      (fun t g => 4 / (5 - g (t - 3))) (n := 2) (by norm_num)
    simpa [P12771497132896886813.f1] using h
  have hf3 : P12771497132896886813.f1 3 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 1, 4] : List ℚ)
      (fun t g => 4 / (5 - g (t - 3))) (n := 3) (by norm_num)
    simpa [P12771497132896886813.f1] using h
  have hf : ∀ k, P12771497132896886813.f1 k =
      if k = 0 then 0 else if k % 3 = 0 then 4 else 1 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 4
      · interval_cases k <;> norm_num [hf0, hf1, hf2, hf3]
      · have hk4 : 4 ≤ k := by omega
        have hlt : k - 3 < k := by omega
        have hne : k - 3 ≠ 0 := by omega
        have hk0 : k ≠ 0 := by omega
        have hmod : (k - 3) % 3 = k % 3 := by omega
        have hlen : ([0, 1, 1, 4] : List ℚ).length ≤ k := by
          show 4 ≤ k
          omega
        have hrec : P12771497132896886813.f1 k =
            4 / (5 - P12771497132896886813.f1 (k - 3)) := by
          have h := SequenceMachineLib.rec_of_le ([0, 1, 1, 4] : List ℚ)
            (fun t g => 4 / (5 - g (t - 3))) (n := k) hlen
          simpa [P12771497132896886813.f1, hlt] using h
        rw [hrec, ih (k - 3) (by omega)]
        by_cases hm : k % 3 = 0
        · norm_num [hk0, hne, hmod, hm]
        · norm_num [hk0, hne, hmod, hm]
  have hsum : ∀ k, ∑ j ∈ Finset.range (k + 1), P12771497132896886813.f1 j =
      (k : ℚ) + 3 * ((k / 3 : ℕ) : ℚ) := by
    intro k
    induction k with
    | zero => simp [hf0]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, hf (k + 1)]
      have hk1 : k + 1 ≠ 0 := by omega
      rw [if_neg hk1]
      by_cases hm : (k + 1) % 3 = 0
      · rw [if_pos hm]
        have hdiv : (k + 1) / 3 = k / 3 + 1 := by omega
        rw [hdiv]
        simp only [Nat.cast_add, Nat.cast_one]
        ring
      · rw [if_neg hm]
        have hdiv : (k + 1) / 3 = k / 3 := by omega
        rw [hdiv]
        simp only [Nat.cast_add, Nat.cast_one]
        ring
  have hfloor : ⌊(n : ℚ) / 3⌋ = ((n / 3 : ℕ) : ℤ) := by
    have h1 : (3 : ℚ) * ((n / 3 : ℕ) : ℚ) ≤ (n : ℚ) := by
      exact_mod_cast (show 3 * (n / 3) ≤ n by omega)
    have h2 : (n : ℚ) < 3 * (((n / 3 : ℕ) : ℚ) + 1) := by
      exact_mod_cast (show n < 3 * (n / 3 + 1) by omega)
    rw [Int.floor_eq_iff]
    simp only [Int.cast_natCast]
    constructor <;> linarith
  have ha : P12771497132896886813.a n =
      (n : ℚ) + 3 * ((n / 3 : ℕ) : ℚ) := by
    simp only [P12771497132896886813.a, SequenceMachineLib.memo_apply]
    exact hsum n
  have hR : (A047240 (n + 1) : ℚ) =
      (n : ℚ) + 3 * ((n / 3 : ℕ) : ℚ) := by
    have e : A047240 (n + 1) = (n : ℤ) + 3 * ⌊(n : ℚ) / 3⌋ := by
      simp [A047240, A047240.P12426326229461583847.a]
    rw [e, hfloor]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
  rw [ha, hR]
