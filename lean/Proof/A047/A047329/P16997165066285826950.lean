import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[a(n-4)!]` with `a(0)=1, a(1)=2, a(2)=2, a(3)=1, a(4)=2` -/
theorem A047329.P16997165066285826950.correct : A047329.P16997165066285826950.Spec := by
  have hf0 : P16997165066285826950.f1 0 = 1 := by
    have h := @SequenceMachineLib.rec_of_lt ℕ _ ([1, 2, 2, 1, 2] : List ℕ) (fun n g => Nat.factorial (g (n - 4))) 0 (by decide)
    simpa [P16997165066285826950.f1] using h
  have hf1 : P16997165066285826950.f1 1 = 2 := by
    have h := @SequenceMachineLib.rec_of_lt ℕ _ ([1, 2, 2, 1, 2] : List ℕ) (fun n g => Nat.factorial (g (n - 4))) 1 (by decide)
    simpa [P16997165066285826950.f1] using h
  have hf2 : P16997165066285826950.f1 2 = 2 := by
    have h := @SequenceMachineLib.rec_of_lt ℕ _ ([1, 2, 2, 1, 2] : List ℕ) (fun n g => Nat.factorial (g (n - 4))) 2 (by decide)
    simpa [P16997165066285826950.f1] using h
  have hf3 : P16997165066285826950.f1 3 = 1 := by
    have h := @SequenceMachineLib.rec_of_lt ℕ _ ([1, 2, 2, 1, 2] : List ℕ) (fun n g => Nat.factorial (g (n - 4))) 3 (by decide)
    simpa [P16997165066285826950.f1] using h
  have hf4 : P16997165066285826950.f1 4 = 2 := by
    have h := @SequenceMachineLib.rec_of_lt ℕ _ ([1, 2, 2, 1, 2] : List ℕ) (fun n g => Nat.factorial (g (n - 4))) 4 (by decide)
    simpa [P16997165066285826950.f1] using h
  have hf_rec : ∀ k : ℕ, 5 ≤ k → P16997165066285826950.f1 k = Nat.factorial (P16997165066285826950.f1 (k - 4)) := by
    intro k hk
    have h := @SequenceMachineLib.rec_of_le ℕ _ ([1, 2, 2, 1, 2] : List ℕ) (fun n g => Nat.factorial (g (n - 4))) k (by simpa using hk)
    have hlt : k - 4 < k := by omega
    simpa [P16997165066285826950.f1, hlt] using h
  have hb0 : P9670378678923019251.a 0 = (1 : ℤ) := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([1, 3, 5, 6, 8] : List ℤ) (fun n g => g (n - 1) + g (n - 4) - g (n - 5)) 0 (by decide)
    simpa [P9670378678923019251.a] using h
  have hb1 : P9670378678923019251.a 1 = (3 : ℤ) := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([1, 3, 5, 6, 8] : List ℤ) (fun n g => g (n - 1) + g (n - 4) - g (n - 5)) 1 (by decide)
    simpa [P9670378678923019251.a] using h
  have hb2 : P9670378678923019251.a 2 = (5 : ℤ) := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([1, 3, 5, 6, 8] : List ℤ) (fun n g => g (n - 1) + g (n - 4) - g (n - 5)) 2 (by decide)
    simpa [P9670378678923019251.a] using h
  have hb3 : P9670378678923019251.a 3 = (6 : ℤ) := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([1, 3, 5, 6, 8] : List ℤ) (fun n g => g (n - 1) + g (n - 4) - g (n - 5)) 3 (by decide)
    simpa [P9670378678923019251.a] using h
  have hb4 : P9670378678923019251.a 4 = (8 : ℤ) := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([1, 3, 5, 6, 8] : List ℤ) (fun n g => g (n - 1) + g (n - 4) - g (n - 5)) 4 (by decide)
    simpa [P9670378678923019251.a] using h
  have hb_rec : ∀ k : ℕ, 5 ≤ k → P9670378678923019251.a k = P9670378678923019251.a (k - 1) + P9670378678923019251.a (k - 4) - P9670378678923019251.a (k - 5) := by
    intro k hk
    have h := @SequenceMachineLib.rec_of_le ℤ _ ([1, 3, 5, 6, 8] : List ℤ) (fun n g => g (n - 1) + g (n - 4) - g (n - 5)) k (by simpa using hk)
    have h1 : k - 1 < k := by omega
    have h4 : k - 4 < k := by omega
    have h5 : k - 5 < k := by omega
    simpa [P9670378678923019251.a, h1, h4, h5] using h
  have hf_val : ∀ k : ℕ, P16997165066285826950.f1 k = 1 ∨ P16997165066285826950.f1 k = 2 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 5
      · have hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
        rcases hc with rfl | rfl | rfl | rfl | rfl <;> simp [hf0, hf1, hf2, hf3, hf4]
      · have hk5 : 5 ≤ k := by omega
        rw [hf_rec k hk5]
        rcases ih (k - 4) (by omega) with h | h <;> rw [h] <;> decide
  have hf_period : ∀ k : ℕ, 5 ≤ k → P16997165066285826950.f1 k = P16997165066285826950.f1 (k - 4) := by
    intro k hk
    rw [hf_rec k hk]
    rcases hf_val (k - 4) with h | h <;> rw [h] <;> decide
  have ha : ∀ m : ℕ, P16997165066285826950.a m = ∑ j ∈ Finset.range (m + 1), P16997165066285826950.f1 j := by
    intro m
    simp only [P16997165066285826950.a, SequenceMachineLib.memo_apply]
  have key : ∀ n : ℕ, (P16997165066285826950.a n : ℤ) = P9670378678923019251.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 5
      · have hc : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
        rcases hc with rfl | rfl | rfl | rfl | rfl <;> norm_num [ha, Finset.sum_range_succ, hf0, hf1, hf2, hf3, hf4, hb0, hb1, hb2, hb3, hb4]
      · have hn5 : 5 ≤ n := by omega
        have ih1 := ih (n - 1) (by omega)
        have ih4 := ih (n - 4) (by omega)
        have ih5 := ih (n - 5) (by omega)
        have hAn_nat : P16997165066285826950.a n = P16997165066285826950.a (n - 1) + P16997165066285826950.f1 n := by
          rw [ha n, ha (n - 1)]
          have e1 : (n - 1) + 1 = n := by omega
          rw [e1]
          exact Finset.sum_range_succ _ _
        have hA4_nat : P16997165066285826950.a (n - 4) = P16997165066285826950.a (n - 5) + P16997165066285826950.f1 (n - 4) := by
          rw [ha (n - 4), ha (n - 5)]
          have e5 : (n - 5) + 1 = n - 4 := by omega
          rw [e5]
          exact Finset.sum_range_succ _ _
        have hAnz : (P16997165066285826950.a n : ℤ) = (P16997165066285826950.a (n - 1) : ℤ) + (P16997165066285826950.f1 n : ℤ) := by
          exact_mod_cast hAn_nat
        have hA4z : (P16997165066285826950.a (n - 4) : ℤ) = (P16997165066285826950.a (n - 5) : ℤ) + (P16997165066285826950.f1 (n - 4) : ℤ) := by
          exact_mod_cast hA4_nat
        have hfz : (P16997165066285826950.f1 n : ℤ) = (P16997165066285826950.f1 (n - 4) : ℤ) := by
          exact_mod_cast hf_period n hn5
        rw [hAnz, hfz, hb_rec n hn5]
        linarith [ih1, ih4, ih5, hA4z]
  intro n
  simpa [A047329] using key n
