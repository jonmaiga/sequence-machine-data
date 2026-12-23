import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[∑[(a(n-2)²-1)^n]]` with `a(0)=0, a(1)=1` -/
theorem A047392.P491640622233493102.correct : A047392.P491640622233493102.Spec := by
  have hf2pair : ∀ n : ℕ,
        (P491640622233493102.f2 n =
          if n = 1 then 1 else if n % 4 = 2 then 1 else if n % 4 = 1 then -1 else 0) ∧
        (P491640622233493102.f2 (n + 1) =
          if n + 1 = 1 then 1 else if (n + 1) % 4 = 2 then 1 else if (n + 1) % 4 = 1 then -1 else 0) := by
    intro n
    induction n with
    | zero =>
      constructor
      · have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 1]
          (fun n f2 => (f2 (n - 2) ^ 2 - 1) ^ n) (n := 0) (by simp)
        simpa [P491640622233493102.f2] using h
      · have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 1]
          (fun n f2 => (f2 (n - 2) ^ 2 - 1) ^ n) (n := 1) (by simp)
        simpa [P491640622233493102.f2] using h
    | succ m IH =>
      obtain ⟨IHm, IHm1⟩ := IH
      refine ⟨IHm1, ?_⟩
      have hrec : P491640622233493102.f2 (m + 1 + 1) =
          (P491640622233493102.f2 m ^ 2 - 1) ^ (m + 1 + 1) := by
        have hle : ([0, 1] : List ℤ).length ≤ m + 1 + 1 := by
          simp
        have h := SequenceMachineLib.rec_of_le (α := ℤ) [0, 1]
          (fun n f2 => (f2 (n - 2) ^ 2 - 1) ^ n) (n := m + 1 + 1) hle
        simpa [P491640622233493102.f2] using h
      by_cases hm1 : m = 1
      · subst hm1
        simp [hrec, IHm]
      · have hn1 : m + 1 + 1 ≠ 1 := by omega
        have hn0 : m + 1 + 1 ≠ 0 := by omega
        have hmod : (m + 1 + 1) % 4 = 0 ∨ (m + 1 + 1) % 4 = 1 ∨
            (m + 1 + 1) % 4 = 2 ∨ (m + 1 + 1) % 4 = 3 := by omega
        rcases hmod with hcase | hcase | hcase | hcase
        · have hmmod : m % 4 = 2 := by omega
          rw [hrec, IHm]
          simp [hn1, hn0, hm1, hmmod, hcase]
        · have hmmod : m % 4 = 3 := by omega
          have hodd : (-1 : ℤ) ^ (m + 1 + 1) = -1 := by
            obtain ⟨k, hk⟩ : Odd (m + 1 + 1) := ⟨(m + 1 + 1) / 2, by omega⟩
            rw [hk]
            simp [pow_add, pow_mul]
          rw [hrec, IHm]
          simp [hn1, hm1, hmmod, hcase, hodd]
        · have hmmod : m % 4 = 0 := by omega
          have heven : (-1 : ℤ) ^ (m + 1 + 1) = 1 := by
            obtain ⟨k, hk⟩ : Even (m + 1 + 1) := ⟨(m + 1 + 1) / 2, by omega⟩
            rw [hk, pow_add, ← pow_two, ← pow_mul, mul_comm k 2, pow_mul]
            simp
          rw [hrec, IHm]
          simp [hn1, hm1, hmmod, hcase, heven]
        · have hmmod : m % 4 = 1 := by omega
          rw [hrec, IHm]
          simp [hn1, hn0, hm1, hmmod, hcase]
  have hf2 : ∀ n : ℕ, P491640622233493102.f2 n =
      if n = 1 then 1 else if n % 4 = 2 then 1 else if n % 4 = 1 then -1 else 0 :=
    fun n => (hf2pair n).1
  have hf1_step : ∀ n : ℕ, P491640622233493102.f1 (n + 1) =
      P491640622233493102.f1 n + P491640622233493102.f2 (n + 1) := by
    intro n
    simp only [P491640622233493102.f1, SequenceMachineLib.memo_apply, Finset.sum_range_succ]
  have hf1 : ∀ n : ℕ, P491640622233493102.f1 n =
      if n = 0 then 0 else if n % 4 = 1 then 1 else 2 := by
    intro n
    induction n with
    | zero =>
      have h0 : P491640622233493102.f1 0 = P491640622233493102.f2 0 := by
        simp [P491640622233493102.f1, Finset.sum_range_succ]
      rw [h0, hf2 0]
      simp
    | succ m IH =>
      rw [hf1_step m, IH, hf2 (m + 1)]
      by_cases hm0 : m = 0
      · subst hm0
        simp
      · have hmp0 : m + 1 ≠ 0 := by omega
        have hmp1 : m + 1 ≠ 1 := by omega
        have hmod : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
        rcases hmod with hcase | hcase | hcase | hcase
        · have hmpmod : (m + 1) % 4 = 1 := by omega
          simp [hm0, hcase, hmpmod, hmp0, hmp1]
        · have hmpmod : (m + 1) % 4 = 2 := by omega
          simp [hm0, hcase, hmpmod, hmp0, hmp1]
        · have hmpmod : (m + 1) % 4 = 3 := by omega
          simp [hm0, hcase, hmpmod, hmp0, hmp1]
        · have hmpmod : (m + 1) % 4 = 0 := by omega
          simp [hm0, hcase, hmpmod, hmp0, hmp1]
  have ha_step : ∀ n : ℕ, P491640622233493102.a (n + 1) =
      P491640622233493102.a n + P491640622233493102.f1 (n + 1) := by
    intro n
    simp only [P491640622233493102.a, SequenceMachineLib.memo_apply, Finset.sum_range_succ]
  have hanat : ∀ n : ℕ, P491640622233493102.a n =
      (n : ℤ) + ((3 * n / 4 : ℕ) : ℤ) := by
    intro n
    induction n with
    | zero =>
      have h0 : P491640622233493102.a 0 = P491640622233493102.f1 0 := by
        simp [P491640622233493102.a, Finset.sum_range_succ]
      rw [h0, hf1 0]
      simp
    | succ m IH =>
      rw [ha_step m, IH, hf1 (m + 1)]
      have hmp0 : m + 1 ≠ 0 := by omega
      have hmod : (m + 1) % 4 = 0 ∨ (m + 1) % 4 = 1 ∨
          (m + 1) % 4 = 2 ∨ (m + 1) % 4 = 3 := by omega
      rcases hmod with hcase | hcase | hcase | hcase
      · have hdiv : 3 * (m + 1) / 4 = 3 * m / 4 + 1 := by omega
        have hval : (if m + 1 = 0 then (0 : ℤ) else if (m + 1) % 4 = 1 then 1 else 2) = 2 := by
          simp [hmp0, hcase]
        rw [hdiv, hval]
        push_cast
        ring
      · have hdiv : 3 * (m + 1) / 4 = 3 * m / 4 := by omega
        have hval : (if m + 1 = 0 then (0 : ℤ) else if (m + 1) % 4 = 1 then 1 else 2) = 1 := by
          simp [hmp0, hcase]
        rw [hdiv, hval]
        push_cast
        ring
      · have hdiv : 3 * (m + 1) / 4 = 3 * m / 4 + 1 := by omega
        have hval : (if m + 1 = 0 then (0 : ℤ) else if (m + 1) % 4 = 1 then 1 else 2) = 2 := by
          simp [hmp0, hcase]
        rw [hdiv, hval]
        push_cast
        ring
      · have hdiv : 3 * (m + 1) / 4 = 3 * m / 4 + 1 := by omega
        have hval : (if m + 1 = 0 then (0 : ℤ) else if (m + 1) % 4 = 1 then 1 else 2) = 2 := by
          simp [hmp0, hcase]
        rw [hdiv, hval]
        push_cast
        ring
  intro n
  have hfloor : ⌊(3 * (n : ℚ)) / 4⌋ = ((3 * n / 4 : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff]
    have hle : 4 * (3 * n / 4) ≤ 3 * n := by omega
    have hlt : 3 * n < 4 * (3 * n / 4) + 4 := by omega
    have hleQ : (4 : ℚ) * ((3 * n / 4 : ℕ) : ℚ) ≤ 3 * (n : ℚ) := by exact_mod_cast hle
    have hltQ : 3 * (n : ℚ) < (4 : ℚ) * ((3 * n / 4 : ℕ) : ℚ) + 4 := by exact_mod_cast hlt
    constructor
    · simp only [Int.cast_natCast]
      linarith
    · simp only [Int.cast_natCast]
      linarith
  rw [hanat n]
  simp only [A047392, A047392.P7919398381241261674.a,
    SequenceMachineLib.memo_apply, Nat.add_sub_cancel, hfloor]
