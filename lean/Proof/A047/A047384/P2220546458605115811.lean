import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `A016861(n)%A047438(n+1)` -/
theorem A047384.P2220546458605115811.correct : A047384.P2220546458605115811.Spec := by
  intro n
  simp only [P2220546458605115811.a, SequenceMachineLib.memo_apply]
  have hBapp : ∀ m, A047438 (m + 1) = A047438.P1700189770718513852.a m := by
    intro m
    simp [A047438]
  have hCapp : ∀ m, A047384 (m + 1) = A047384.P10593190463419592005.a m := by
    intro m
    simp [A047384]
  rw [hBapp n, hCapp n]
  have hnum : ∀ m, A016861 m = ((5 * m + 1 : ℕ) : ℤ) := by
    intro m
    simp [A016861, A016861.P12760207785627616280.a]
  have key : ∀ n, A047438.P1700189770718513852.a n = 8 * ((n / 3 : ℕ) : ℤ) + (if n % 3 = 0 then (1 : ℤ) else if n % 3 = 1 then (5 : ℤ) else (6 : ℤ)) ∧ A047384.P10593190463419592005.a n = 7 * ((n / 3 : ℕ) : ℤ) + (if n % 3 = 0 then (0 : ℤ) else if n % 3 = 1 then (1 : ℤ) else (5 : ℤ)) := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n IH
    by_cases hn : n < 4
    · interval_cases n <;> norm_num [A047438.P1700189770718513852.a, A047384.P10593190463419592005.a, SequenceMachineLib.rec_of_lt]
    · have hlenB : ([1, 5, 6, 9] : List ℤ).length ≤ n := by simp; omega
      have hlenC : ([0, 1, 5, 7] : List ℤ).length ≤ n := by simp; omega
      have hrecB : A047438.P1700189770718513852.a n = A047438.P1700189770718513852.a (n - 1) + A047438.P1700189770718513852.a (n - 3) - A047438.P1700189770718513852.a (n - 4) := by
        have h := SequenceMachineLib.rec_of_le ([1, 5, 6, 9] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) hlenB
        simp only [A047438.P1700189770718513852.a]
        rw [h]
        simp [show n - 1 < n by omega, show n - 3 < n by omega, show n - 4 < n by omega]
      have hrecC : A047384.P10593190463419592005.a n = A047384.P10593190463419592005.a (n - 1) + A047384.P10593190463419592005.a (n - 3) - A047384.P10593190463419592005.a (n - 4) := by
        have h := SequenceMachineLib.rec_of_le ([0, 1, 5, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) hlenC
        simp only [A047384.P10593190463419592005.a]
        rw [h]
        simp [show n - 1 < n by omega, show n - 3 < n by omega, show n - 4 < n by omega]
      have hmod3 : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
      rcases hmod3 with hmod3 | hmod3 | hmod3
      · obtain ⟨m, rfl⟩ : ∃ m, n = 3 * m + 6 := ⟨n / 3 - 2, by omega⟩
        have e1 : 3 * m + 6 - 1 = 3 * (m + 1) + 2 := by omega
        have e3 : 3 * m + 6 - 3 = 3 * (m + 1) := by omega
        have e4 : 3 * m + 6 - 4 = 3 * m + 2 := by omega
        rw [e1, e3, e4] at hrecB hrecC
        have ih1 := IH (3 * (m + 1) + 2) (by omega)
        have ih3 := IH (3 * (m + 1)) (by omega)
        have ih4 := IH (3 * m + 2) (by omega)
        have hd1 : (3 * (m + 1) + 2) / 3 = m + 1 := by omega
        have hm1 : (3 * (m + 1) + 2) % 3 = 2 := by omega
        have hd3 : (3 * (m + 1)) / 3 = m + 1 := by omega
        have hm3 : (3 * (m + 1)) % 3 = 0 := by omega
        have hd4 : (3 * m + 2) / 3 = m := by omega
        have hm4 : (3 * m + 2) % 3 = 2 := by omega
        rw [hd1, hm1] at ih1
        rw [hd3, hm3] at ih3
        rw [hd4, hm4] at ih4
        have hd : (3 * m + 6) / 3 = m + 2 := by omega
        have hm : (3 * m + 6) % 3 = 0 := by omega
        constructor
        · rw [hrecB, ih1.1, ih3.1, ih4.1, hd, hm] <;> norm_num <;> push_cast <;> ring
        · rw [hrecC, ih1.2, ih3.2, ih4.2, hd, hm] <;> norm_num <;> push_cast <;> ring
      · obtain ⟨m, rfl⟩ : ∃ m, n = 3 * m + 4 := ⟨n / 3 - 1, by omega⟩
        have e1 : 3 * m + 4 - 1 = 3 * (m + 1) := by omega
        have e3 : 3 * m + 4 - 3 = 3 * m + 1 := by omega
        have e4 : 3 * m + 4 - 4 = 3 * m := by omega
        rw [e1, e3, e4] at hrecB hrecC
        have ih1 := IH (3 * (m + 1)) (by omega)
        have ih3 := IH (3 * m + 1) (by omega)
        have ih4 := IH (3 * m) (by omega)
        have hd1 : (3 * (m + 1)) / 3 = m + 1 := by omega
        have hm1 : (3 * (m + 1)) % 3 = 0 := by omega
        have hd3 : (3 * m + 1) / 3 = m := by omega
        have hm3 : (3 * m + 1) % 3 = 1 := by omega
        have hd4 : (3 * m) / 3 = m := by omega
        have hm4 : (3 * m) % 3 = 0 := by omega
        rw [hd1, hm1] at ih1
        rw [hd3, hm3] at ih3
        rw [hd4, hm4] at ih4
        have hd : (3 * m + 4) / 3 = m + 1 := by omega
        have hm : (3 * m + 4) % 3 = 1 := by omega
        constructor
        · rw [hrecB, ih1.1, ih3.1, ih4.1, hd, hm] <;> norm_num <;> push_cast <;> ring
        · rw [hrecC, ih1.2, ih3.2, ih4.2, hd, hm] <;> norm_num <;> push_cast <;> ring
      · obtain ⟨m, rfl⟩ : ∃ m, n = 3 * m + 5 := ⟨n / 3 - 1, by omega⟩
        have e1 : 3 * m + 5 - 1 = 3 * (m + 1) + 1 := by omega
        have e3 : 3 * m + 5 - 3 = 3 * m + 2 := by omega
        have e4 : 3 * m + 5 - 4 = 3 * m + 1 := by omega
        rw [e1, e3, e4] at hrecB hrecC
        have ih1 := IH (3 * (m + 1) + 1) (by omega)
        have ih3 := IH (3 * m + 2) (by omega)
        have ih4 := IH (3 * m + 1) (by omega)
        have hd1 : (3 * (m + 1) + 1) / 3 = m + 1 := by omega
        have hm1 : (3 * (m + 1) + 1) % 3 = 1 := by omega
        have hd3 : (3 * m + 2) / 3 = m := by omega
        have hm3 : (3 * m + 2) % 3 = 2 := by omega
        have hd4 : (3 * m + 1) / 3 = m := by omega
        have hm4 : (3 * m + 1) % 3 = 1 := by omega
        rw [hd1, hm1] at ih1
        rw [hd3, hm3] at ih3
        rw [hd4, hm4] at ih4
        have hd : (3 * m + 5) / 3 = m + 1 := by omega
        have hm : (3 * m + 5) % 3 = 2 := by omega
        constructor
        · rw [hrecB, ih1.1, ih3.1, ih4.1, hd, hm] <;> norm_num <;> push_cast <;> ring
        · rw [hrecC, ih1.2, ih3.2, ih4.2, hd, hm] <;> norm_num <;> push_cast <;> ring
  have hk := key n
  have hmod3 : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hmod3 with hmod3 | hmod3 | hmod3
  · obtain ⟨k, rfl⟩ : ∃ k, n = 3 * k := ⟨n / 3, by omega⟩
    have hd : (3 * k) / 3 = k := by omega
    have hm : (3 * k) % 3 = 0 := by omega
    have hB : A047438.P1700189770718513852.a (3 * k) = ((8 * k + 1 : ℕ) : ℤ) := by
      have h := hk.1
      rw [hd, hm] at h
      norm_num at h
      rw [h] <;> push_cast <;> ring
    have hC : A047384.P10593190463419592005.a (3 * k) = ((7 * k : ℕ) : ℤ) := by
      have h := hk.2
      rw [hd, hm] at h
      norm_num at h
      rw [h] <;> push_cast <;> ring
    have hmodnat : (5 * (3 * k) + 1) % (8 * k + 1) = 7 * k := by
      rw [show 5 * (3 * k) + 1 = 7 * k + (8 * k + 1) * 1 by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    rw [hnum (3 * k), hB, hC]
    exact congrArg (fun m : ℕ => (m : ℤ)) hmodnat
  · obtain ⟨k, rfl⟩ : ∃ k, n = 3 * k + 1 := ⟨n / 3, by omega⟩
    have hd : (3 * k + 1) / 3 = k := by omega
    have hm : (3 * k + 1) % 3 = 1 := by omega
    have hB : A047438.P1700189770718513852.a (3 * k + 1) = ((8 * k + 5 : ℕ) : ℤ) := by
      have h := hk.1
      rw [hd, hm] at h
      norm_num at h
      rw [h] <;> push_cast <;> ring
    have hC : A047384.P10593190463419592005.a (3 * k + 1) = ((7 * k + 1 : ℕ) : ℤ) := by
      have h := hk.2
      rw [hd, hm] at h
      norm_num at h
      rw [h] <;> push_cast <;> ring
    have hmodnat : (5 * (3 * k + 1) + 1) % (8 * k + 5) = 7 * k + 1 := by
      rw [show 5 * (3 * k + 1) + 1 = (7 * k + 1) + (8 * k + 5) * 1 by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    rw [hnum (3 * k + 1), hB, hC]
    exact congrArg (fun m : ℕ => (m : ℤ)) hmodnat
  · obtain ⟨k, rfl⟩ : ∃ k, n = 3 * k + 2 := ⟨n / 3, by omega⟩
    have hd : (3 * k + 2) / 3 = k := by omega
    have hm : (3 * k + 2) % 3 = 2 := by omega
    have hB : A047438.P1700189770718513852.a (3 * k + 2) = ((8 * k + 6 : ℕ) : ℤ) := by
      have h := hk.1
      rw [hd, hm] at h
      norm_num at h
      rw [h] <;> push_cast <;> ring
    have hC : A047384.P10593190463419592005.a (3 * k + 2) = ((7 * k + 5 : ℕ) : ℤ) := by
      have h := hk.2
      rw [hd, hm] at h
      norm_num at h
      rw [h] <;> push_cast <;> ring
    have hmodnat : (5 * (3 * k + 2) + 1) % (8 * k + 6) = 7 * k + 5 := by
      rw [show 5 * (3 * k + 2) + 1 = (7 * k + 5) + (8 * k + 6) * 1 by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    rw [hnum (3 * k + 2), hB, hC]
    exact congrArg (fun m : ℕ => (m : ℤ)) hmodnat
