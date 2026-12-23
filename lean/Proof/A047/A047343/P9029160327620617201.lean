import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[dr(3*n)²%7]+1` -/
theorem A047343.P9029160327620617201.correct : A047343.P9029160327620617201.Spec := by
  intro n
  have hf0 : A047343.P9029160327620617201.f1 0 = 0 := by
    simp [A047343.P9029160327620617201.f1, SequenceMachineLib.digitalRoot]
  have hf_aux : ∀ j : ℕ, 1 ≤ j →
      A047343.P9029160327620617201.f1 j = (1 + (3 * j - 1) % 9) ^ 2 % 7 := by
    intro j hj
    have hjz : (1 : ℤ) ≤ (j : ℤ) := by exact_mod_cast hj
    have hne : 3 * (j : ℤ) ≠ 0 := by omega
    have hnatAbs : (3 * (j : ℤ)).natAbs = 3 * j := by
      have hcast : 3 * (j : ℤ) = ((3 * j : ℕ) : ℤ) := by simp
      rw [hcast, Int.natAbs_natCast]
    simp only [A047343.P9029160327620617201.f1, SequenceMachineLib.memo_apply]
    unfold SequenceMachineLib.digitalRoot
    rw [if_neg hne, hnatAbs]
  have hfpos : ∀ j : ℕ, 1 ≤ j → A047343.P9029160327620617201.f1 j =
      if j % 3 = 1 then 2 else if j % 3 = 2 then 1 else 4 := by
    intro j hj
    have hlt : j % 3 < 3 := Nat.mod_lt _ (by norm_num)
    have hc : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
    rcases hc with h | h | h
    · have hm : (3 * j - 1) % 9 = 8 := by omega
      rw [hf_aux j hj, hm]
      have e1 : ¬ j % 3 = 1 := by omega
      have e2 : ¬ j % 3 = 2 := by omega
      simp [e1, e2]
    · have hm : (3 * j - 1) % 9 = 2 := by omega
      rw [hf_aux j hj, hm]
      simp [h]
    · have hm : (3 * j - 1) % 9 = 5 := by omega
      rw [hf_aux j hj, hm]
      have e1 : ¬ j % 3 = 1 := by omega
      simp [e1, h]
  have hAstep : ∀ k : ℕ, 1 ≤ k →
      A047343.P9029160327620617201.a k =
        A047343.P9029160327620617201.a (k - 1) +
          A047343.P9029160327620617201.f1 k := by
    intro k hk
    have hk1 : (k - 1) + 1 = k := by omega
    simp only [A047343.P9029160327620617201.a, SequenceMachineLib.memo_apply]
    rw [hk1, Finset.sum_range_succ]
    ring
  have hf1 : A047343.P9029160327620617201.f1 1 = 2 := by
    simpa using hfpos 1 (by norm_num)
  have hf2 : A047343.P9029160327620617201.f1 2 = 1 := by
    simpa using hfpos 2 (by norm_num)
  have hf3 : A047343.P9029160327620617201.f1 3 = 4 := by
    simpa using hfpos 3 (by norm_num)
  have ha0 : A047343.P9029160327620617201.a 0 = 1 := by
    simp [A047343.P9029160327620617201.a, hf0]
  have ha1 : A047343.P9029160327620617201.a 1 = 3 := by
    have h := hAstep 1 (by norm_num)
    simp only [show (1 : ℕ) - 1 = 0 from rfl, ha0, hf1] at h
    exact h
  have ha2 : A047343.P9029160327620617201.a 2 = 4 := by
    have h := hAstep 2 (by norm_num)
    simp only [show (2 : ℕ) - 1 = 1 from rfl, ha1, hf2] at h
    exact h
  have ha3 : A047343.P9029160327620617201.a 3 = 8 := by
    have h := hAstep 3 (by norm_num)
    simp only [show (3 : ℕ) - 1 = 2 from rfl, ha2, hf3] at h
    exact h
  have hB0 : A047343.P17643466756452464864.a 0 = 1 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([1, 3, 4, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 0 (by decide)
    simpa [A047343.P17643466756452464864.a] using h
  have hB1 : A047343.P17643466756452464864.a 1 = 3 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([1, 3, 4, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 1 (by decide)
    simpa [A047343.P17643466756452464864.a] using h
  have hB2 : A047343.P17643466756452464864.a 2 = 4 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([1, 3, 4, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 2 (by decide)
    simpa [A047343.P17643466756452464864.a] using h
  have hB3 : A047343.P17643466756452464864.a 3 = 8 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([1, 3, 4, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 3 (by decide)
    simpa [A047343.P17643466756452464864.a] using h
  have key : ∀ k : ℕ, (A047343.P9029160327620617201.a k : ℤ) =
      A047343.P17643466756452464864.a k := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases hk : k < 4
      · interval_cases k
        · simp [ha0, hB0]
        · simp [ha1, hB1]
        · simp [ha2, hB2]
        · simp [ha3, hB3]
      · have hk4 : 4 ≤ k := by omega
        have hBrec : A047343.P17643466756452464864.a k =
            A047343.P17643466756452464864.a (k - 1) +
              A047343.P17643466756452464864.a (k - 3) -
                A047343.P17643466756452464864.a (k - 4) := by
          have hlen : ([1, 3, 4, 8] : List ℤ).length ≤ k := hk4
          have h := @SequenceMachineLib.rec_of_le ℤ _ ([1, 3, 4, 8] : List ℤ)
            (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) k hlen
          simp only [A047343.P17643466756452464864.a]
          rw [h]
          simp [show k - 1 < k by omega, show k - 3 < k by omega,
            show k - 4 < k by omega]
        have ih1 := ih (k - 1) (by omega)
        have ih3 := ih (k - 3) (by omega)
        have ih4 := ih (k - 4) (by omega)
        have hAk : (A047343.P9029160327620617201.a k : ℤ) =
            (A047343.P9029160327620617201.a (k - 1) : ℤ) +
              (A047343.P9029160327620617201.f1 k : ℤ) := by
          have hnat := hAstep k (by omega)
          rw [hnat]
          push_cast
          ring
        have hAk3 : (A047343.P9029160327620617201.a (k - 3) : ℤ) =
            (A047343.P9029160327620617201.a (k - 4) : ℤ) +
              (A047343.P9029160327620617201.f1 (k - 3) : ℤ) := by
          have hnat := hAstep (k - 3) (by omega)
          have e : k - 3 - 1 = k - 4 := by omega
          rw [e] at hnat
          rw [hnat]
          push_cast
          ring
        have hf_eq : A047343.P9029160327620617201.f1 k =
            A047343.P9029160327620617201.f1 (k - 3) := by
          rw [hfpos k (by omega), hfpos (k - 3) (by omega)]
          have hm : k % 3 = (k - 3) % 3 := by omega
          rw [hm]
        have hf_int : (A047343.P9029160327620617201.f1 k : ℤ) =
            (A047343.P9029160327620617201.f1 (k - 3) : ℤ) := by
          exact_mod_cast hf_eq
        rw [hBrec, ← ih1, ← ih3, ← ih4]
        linarith
  have hR : A047343 (n + 1) = A047343.P17643466756452464864.a n := by
    simp [A047343]
  rw [hR]
  exact key n
