import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∪[2*n, 3*n]+1` -/
theorem A047251.P9005619385061813841.correct : A047251.P9005619385061813841.Spec := by
  intro n
  classical
  have arith_true : ∀ m : ℕ, m % 2 = 0 ∨ m % 3 = 0 →
      (m + 1) / 2 + (m + 2) / 3 - (m + 5) / 6 + 1 =
        ((m + 1) + 1) / 2 + ((m + 1) + 2) / 3 - ((m + 1) + 5) / 6 := by
    intro m hm
    have hr : m % 6 = 0 ∨ m % 6 = 1 ∨ m % 6 = 2 ∨ m % 6 = 3 ∨ m % 6 = 4 ∨ m % 6 = 5 := by
      have hlt := Nat.mod_lt m (show 0 < 6 by norm_num)
      omega
    rcases hr with h | h | h | h | h | h <;> omega
  have arith_false : ∀ m : ℕ, ¬ (m % 2 = 0 ∨ m % 3 = 0) →
      (m + 1) / 2 + (m + 2) / 3 - (m + 5) / 6 =
        ((m + 1) + 1) / 2 + ((m + 1) + 2) / 3 - ((m + 1) + 5) / 6 := by
    intro m hm
    have hr : m % 6 = 0 ∨ m % 6 = 1 ∨ m % 6 = 2 ∨ m % 6 = 3 ∨ m % 6 = 4 ∨ m % 6 = 5 := by
      have hlt := Nat.mod_lt m (show 0 < 6 by norm_num)
      omega
    rcases hr with h | h | h | h | h | h <;> omega
  have arith_hpC : ∀ k : ℕ,
      (6 * (k / 4) + (if k % 4 = 0 then 0 else if k % 4 = 1 then 2 else
        if k % 4 = 2 then 3 else 4)) % 2 = 0 ∨
      (6 * (k / 4) + (if k % 4 = 0 then 0 else if k % 4 = 1 then 2 else
        if k % 4 = 2 then 3 else 4)) % 3 = 0 := by
    intro k
    have hr : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by
      have hlt := Nat.mod_lt k (show 0 < 4 by norm_num)
      omega
    rcases hr with h | h | h | h
    · rw [if_pos h]
      left
      omega
    · have h0 : ¬ k % 4 = 0 := by omega
      rw [if_neg h0, if_pos h]
      left
      omega
    · have h0 : ¬ k % 4 = 0 := by omega
      have h1 : ¬ k % 4 = 1 := by omega
      rw [if_neg h0, if_neg h1, if_pos h]
      right
      omega
    · have h0 : ¬ k % 4 = 0 := by omega
      have h1 : ¬ k % 4 = 1 := by omega
      have h2 : ¬ k % 4 = 2 := by omega
      rw [if_neg h0, if_neg h1, if_neg h2]
      left
      omega
  have arith_countC : ∀ k : ℕ,
      ((6 * (k / 4) + (if k % 4 = 0 then 0 else if k % 4 = 1 then 2 else
        if k % 4 = 2 then 3 else 4)) + 1) / 2 +
      ((6 * (k / 4) + (if k % 4 = 0 then 0 else if k % 4 = 1 then 2 else
        if k % 4 = 2 then 3 else 4)) + 2) / 3 -
      ((6 * (k / 4) + (if k % 4 = 0 then 0 else if k % 4 = 1 then 2 else
        if k % 4 = 2 then 3 else 4)) + 5) / 6 = k := by
    intro k
    have hr : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by
      have hlt := Nat.mod_lt k (show 0 < 4 by norm_num)
      omega
    rcases hr with h | h | h | h <;> simp [h] <;> omega
  have arith_a : ∀ k : ℕ,
      (6 * (k / 4) + (if k % 4 = 0 then 0 else if k % 4 = 1 then 2 else
        if k % 4 = 2 then 3 else 4)) + 1 =
      6 * (k / 4) + (if k % 4 = 0 then 1 else if k % 4 = 1 then 3 else
        if k % 4 = 2 then 4 else 5) := by
    intro k
    have hr : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by
      have hlt := Nat.mod_lt k (show 0 < 4 by norm_num)
      omega
    rcases hr with h | h | h | h <;> simp [h] <;> omega
  have arith_step : ∀ m : ℕ, 4 ≤ m →
      (((6 * (m / 4) + (if m % 4 = 0 then 1 else if m % 4 = 1 then 3 else
        if m % 4 = 2 then 4 else 5)) : ℕ) : ℤ) =
      2 * (((6 * ((m - 1) / 4) + (if (m - 1) % 4 = 0 then 1 else
        if (m - 1) % 4 = 1 then 3 else if (m - 1) % 4 = 2 then 4 else 5)) : ℕ) : ℤ) -
      2 * (((6 * ((m - 2) / 4) + (if (m - 2) % 4 = 0 then 1 else
        if (m - 2) % 4 = 1 then 3 else if (m - 2) % 4 = 2 then 4 else 5)) : ℕ) : ℤ) +
      2 * (((6 * ((m - 3) / 4) + (if (m - 3) % 4 = 0 then 1 else
        if (m - 3) % 4 = 1 then 3 else if (m - 3) % 4 = 2 then 4 else 5)) : ℕ) : ℤ) -
      (((6 * ((m - 4) / 4) + (if (m - 4) % 4 = 0 then 1 else
        if (m - 4) % 4 = 1 then 3 else if (m - 4) % 4 = 2 then 4 else 5)) : ℕ) : ℤ) := by
    intro m hm
    have hr : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by
      have hlt := Nat.mod_lt m (show 0 < 4 by norm_num)
      omega
    rcases hr with h | h | h | h
    · have e1 : (m - 1) % 4 = 3 := by omega
      have e2 : (m - 2) % 4 = 2 := by omega
      have e3 : (m - 3) % 4 = 1 := by omega
      have e4 : (m - 4) % 4 = 0 := by omega
      simp [h, e1, e2, e3, e4] <;> omega
    · have e1 : (m - 1) % 4 = 0 := by omega
      have e2 : (m - 2) % 4 = 3 := by omega
      have e3 : (m - 3) % 4 = 2 := by omega
      have e4 : (m - 4) % 4 = 1 := by omega
      simp [h, e1, e2, e3, e4] <;> omega
    · have e1 : (m - 1) % 4 = 1 := by omega
      have e2 : (m - 2) % 4 = 0 := by omega
      have e3 : (m - 3) % 4 = 3 := by omega
      have e4 : (m - 4) % 4 = 2 := by omega
      simp [h, e1, e2, e3, e4] <;> omega
    · have e1 : (m - 1) % 4 = 2 := by omega
      have e2 : (m - 2) % 4 = 1 := by omega
      have e3 : (m - 3) % 4 = 0 := by omega
      have e4 : (m - 4) % 4 = 3 := by omega
      simp [h, e1, e2, e3, e4] <;> omega
  have hf1 : ∀ j : ℕ, A047251.P9005619385061813841.f1 j = 2 * j := by
    intro j
    simp only [A047251.P9005619385061813841.f1, SequenceMachineLib.memo_apply]
  have hf2 : ∀ j : ℕ, A047251.P9005619385061813841.f2 j = 3 * j := by
    intro j
    simp only [A047251.P9005619385061813841.f2, SequenceMachineLib.memo_apply]
  have hp_iff : ∀ x : ℕ, ((∃ j, A047251.P9005619385061813841.f1 j = x) ∨
      ∃ j, A047251.P9005619385061813841.f2 j = x) ↔ x % 2 = 0 ∨ x % 3 = 0 := by
    intro x
    constructor
    · rintro (⟨j, hj⟩ | ⟨j, hj⟩)
      · left
        rw [hf1 j] at hj
        rw [← hj]
        clear hj
        omega
      · right
        rw [hf2 j] at hj
        rw [← hj]
        clear hj
        omega
    · rintro (h | h)
      · left
        refine ⟨x / 2, ?_⟩
        rw [hf1 (x / 2)]
        omega
      · right
        refine ⟨x / 3, ?_⟩
        rw [hf2 (x / 3)]
        omega
  have hcount : ∀ m : ℕ, Nat.count (fun x => (∃ j,
      A047251.P9005619385061813841.f1 j = x) ∨ ∃ j,
      A047251.P9005619385061813841.f2 j = x) m =
      (m + 1) / 2 + (m + 2) / 3 - (m + 5) / 6 := by
    intro m
    induction m with
    | zero => simp
    | succ m IH =>
      rw [Nat.count_succ, IH]
      by_cases hm : m % 2 = 0 ∨ m % 3 = 0
      · have hpm : (fun x => (∃ j,
            A047251.P9005619385061813841.f1 j = x) ∨ ∃ j,
            A047251.P9005619385061813841.f2 j = x) m :=
          (hp_iff m).mpr hm
        rw [if_pos hpm]
        exact arith_true m hm
      · have hpm : ¬ (fun x => (∃ j,
            A047251.P9005619385061813841.f1 j = x) ∨ ∃ j,
            A047251.P9005619385061813841.f2 j = x) m :=
          fun hh => hm ((hp_iff m).mp hh)
        rw [if_neg hpm, add_zero]
        exact arith_false m hm
  have hpC : (fun x => (∃ j, A047251.P9005619385061813841.f1 j = x) ∨
      ∃ j, A047251.P9005619385061813841.f2 j = x)
      (6 * (n / 4) + (if n % 4 = 0 then 0 else if n % 4 = 1 then 2 else
        if n % 4 = 2 then 3 else 4)) :=
    (hp_iff _).mpr (arith_hpC n)
  have hcountC : Nat.count (fun x => (∃ j,
      A047251.P9005619385061813841.f1 j = x) ∨ ∃ j,
      A047251.P9005619385061813841.f2 j = x)
      (6 * (n / 4) + (if n % 4 = 0 then 0 else if n % 4 = 1 then 2 else
        if n % 4 = 2 then 3 else 4)) = n := by
    rw [hcount]
    exact arith_countC n
  have hnth : Nat.nth (fun x => (∃ j,
      A047251.P9005619385061813841.f1 j = x) ∨ ∃ j,
      A047251.P9005619385061813841.f2 j = x) n =
      6 * (n / 4) + (if n % 4 = 0 then 0 else if n % 4 = 1 then 2 else
        if n % 4 = 2 then 3 else 4) := by
    have h := Nat.nth_count (p := fun x => (∃ j,
      A047251.P9005619385061813841.f1 j = x) ∨ ∃ j,
      A047251.P9005619385061813841.f2 j = x) hpC
    rw [hcountC] at h
    exact h
  have haF : A047251.P9005619385061813841.a n =
      6 * (n / 4) + (if n % 4 = 0 then 1 else if n % 4 = 1 then 3 else
        if n % 4 = 2 then 4 else 5) := by
    simp only [A047251.P9005619385061813841.a,
      SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    rw [hnth]
    exact arith_a n
  have hB0 : A047251.P12400982931357912050.a 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 3, 4, 5] : List ℤ)
      (fun n a => 2 * a (n - 1) - 2 * a (n - 2) + 2 * a (n - 3) - a (n - 4))
      (n := 0) (by decide)
    simpa [A047251.P12400982931357912050.a] using h
  have hB1 : A047251.P12400982931357912050.a 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 3, 4, 5] : List ℤ)
      (fun n a => 2 * a (n - 1) - 2 * a (n - 2) + 2 * a (n - 3) - a (n - 4))
      (n := 1) (by decide)
    simpa [A047251.P12400982931357912050.a] using h
  have hB2 : A047251.P12400982931357912050.a 2 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 3, 4, 5] : List ℤ)
      (fun n a => 2 * a (n - 1) - 2 * a (n - 2) + 2 * a (n - 3) - a (n - 4))
      (n := 2) (by decide)
    simpa [A047251.P12400982931357912050.a] using h
  have hB3 : A047251.P12400982931357912050.a 3 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 3, 4, 5] : List ℤ)
      (fun n a => 2 * a (n - 1) - 2 * a (n - 2) + 2 * a (n - 3) - a (n - 4))
      (n := 3) (by decide)
    simpa [A047251.P12400982931357912050.a] using h
  have hrec : ∀ m : ℕ, 4 ≤ m →
      A047251.P12400982931357912050.a m =
        2 * A047251.P12400982931357912050.a (m - 1) -
        2 * A047251.P12400982931357912050.a (m - 2) +
        2 * A047251.P12400982931357912050.a (m - 3) -
        A047251.P12400982931357912050.a (m - 4) := by
    intro m hm
    have h := SequenceMachineLib.rec_of_le ([1, 3, 4, 5] : List ℤ)
      (fun n a => 2 * a (n - 1) - 2 * a (n - 2) + 2 * a (n - 3) - a (n - 4))
      (n := m) (by simpa using hm)
    simp only [A047251.P12400982931357912050.a]
    rw [h]
    have e1 : m - 1 < m := by omega
    have e2 : m - 2 < m := by omega
    have e3 : m - 3 < m := by omega
    have e4 : m - 4 < m := by omega
    simp [e1, e2, e3, e4]
  have hB : ∀ m : ℕ, A047251.P12400982931357912050.a m =
      ((6 * (m / 4) + (if m % 4 = 0 then 1 else if m % 4 = 1 then 3 else
        if m % 4 = 2 then 4 else 5) : ℕ) : ℤ) := by
    intro m
    refine Nat.strong_induction_on m ?_
    intro m IH
    by_cases hm : m < 4
    · interval_cases m
      · rw [hB0]
        norm_num
      · rw [hB1]
        norm_num
      · rw [hB2]
        norm_num
      · rw [hB3]
        norm_num
    · have hm4 : 4 ≤ m := by omega
      rw [hrec m hm4, IH (m - 1) (by omega), IH (m - 2) (by omega),
        IH (m - 3) (by omega), IH (m - 4) (by omega)]
      exact (arith_step m hm4).symm
  have hRHS : A047251 (n + 1) =
      A047251.P12400982931357912050.a n := by
    simp [A047251]
  rw [hRHS, haF, hB n]
