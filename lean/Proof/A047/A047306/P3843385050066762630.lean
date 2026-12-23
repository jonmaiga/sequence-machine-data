import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `fp[n-(n-1)/7]` -/
theorem A047306.P3843385050066762630.correct : A047306.P3843385050066762630.Spec := by
  intro n
  have hf : ∀ j : ℕ, P3843385050066762630.f1 j = (j : ℚ) - ((j : ℚ) - 1) / 7 := by
    intro j
    simp [P3843385050066762630.f1]
  have hiff : ∀ j : ℕ, ((n : ℚ) < P3843385050066762630.f1 j) ↔ 7 * n < 6 * j + 1 := by
    intro j
    rw [hf j]
    constructor
    · intro h
      have h2 : (7 : ℚ) * (n : ℚ) < 6 * (j : ℚ) + 1 := by linarith
      exact_mod_cast h2
    · intro h
      have h2 : (7 : ℚ) * (n : ℚ) < 6 * (j : ℚ) + 1 := by exact_mod_cast h
      linarith
  by_cases hn0 : n = 0
  · subst hn0
    have hp0 : ((0 : ℕ) : ℚ) < P3843385050066762630.f1 0 := (hiff 0).mpr (by norm_num)
    have hnth0 : Nat.nth (fun j => ((0 : ℕ) : ℚ) < P3843385050066762630.f1 j) 0 = 0 := by
      have h : Nat.nth (fun j => ((0 : ℕ) : ℚ) < P3843385050066762630.f1 j)
          (Nat.count (fun j => ((0 : ℕ) : ℚ) < P3843385050066762630.f1 j) 0) = 0 :=
        Nat.nth_count hp0
      simpa using h
    have ha0 : P3843385050066762630.a 0 = 0 := by
      simp only [P3843385050066762630.a, SequenceMachineLib.memo_apply,
        SequenceMachineLib.nth_eq]
      exact hnth0
    rw [ha0]
    simp only [A047306, P11163622498851156011.a, SequenceMachineLib.memo_apply,
      Nat.add_sub_cancel]
    norm_num
  · have hn1 : 1 ≤ n := by omega
    have hpm : (n : ℚ) < P3843385050066762630.f1 (n + 1 + (n - 1) / 6) :=
      (hiff (n + 1 + (n - 1) / 6)).mpr (by omega)
    have hcount : Nat.count (fun j => (n : ℚ) < P3843385050066762630.f1 j)
        (n + 1 + (n - 1) / 6) = 0 := by
      rw [Nat.count_eq_card_filter_range]
      have hempty : Finset.filter (fun j => (n : ℚ) < P3843385050066762630.f1 j)
          (Finset.range (n + 1 + (n - 1) / 6)) = ∅ := by
        rw [← Finset.subset_empty]
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_range] at hj
        exfalso
        have hnat := (hiff j).mp hj.2
        omega
      rw [hempty, Finset.card_empty]
    have hnth : Nat.nth (fun j => (n : ℚ) < P3843385050066762630.f1 j) 0 =
        n + 1 + (n - 1) / 6 := by
      have h : Nat.nth (fun j => (n : ℚ) < P3843385050066762630.f1 j)
          (Nat.count (fun j => (n : ℚ) < P3843385050066762630.f1 j)
            (n + 1 + (n - 1) / 6)) = n + 1 + (n - 1) / 6 :=
        Nat.nth_count hpm
      rw [hcount] at h
      exact h
    have hfloor : ⌊((n : ℤ) - 1 : ℚ) / 6⌋ = (((n - 1) / 6 : ℕ) : ℤ) := by
      rw [Int.floor_eq_iff]
      have hsubq : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by
        have hz : (((n - 1 : ℕ) : ℤ) : ℚ) = (((n : ℤ) - 1 : ℤ) : ℚ) := by
          exact_mod_cast (show ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 by omega)
        push_cast at hz
        exact hz
      have h1 : 6 * ((n - 1) / 6) ≤ n - 1 := by omega
      have h2 : n - 1 < 6 * ((n - 1) / 6 + 1) := by omega
      have h1q : 6 * (((n - 1) / 6 : ℕ) : ℚ) ≤ (n : ℚ) - 1 := by
        rw [← hsubq]
        exact_mod_cast h1
      have h2q : (n : ℚ) - 1 < 6 * ((((n - 1) / 6 : ℕ) : ℚ) + 1) := by
        rw [← hsubq]
        exact_mod_cast h2
      simp only [Int.cast_sub, Int.cast_natCast, Int.cast_one]
      constructor <;> linarith
    have ha : P3843385050066762630.a n = n + 1 + (n - 1) / 6 := by
      simp only [P3843385050066762630.a, SequenceMachineLib.memo_apply,
        SequenceMachineLib.nth_eq]
      exact hnth
    rw [ha]
    simp only [A047306, P11163622498851156011.a, SequenceMachineLib.memo_apply,
      Nat.add_sub_cancel]
    rw [hfloor]
    omega
