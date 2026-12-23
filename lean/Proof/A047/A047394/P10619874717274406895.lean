import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[gcd(10, a(n-3))]` with `a(0)=0, a(1)=1, a(2)=5, a(3)=2` -/
theorem A047394.P10619874717274406895.correct : A047394.P10619874717274406895.Spec := by
  intro n
  have hf : ∀ k, P10619874717274406895.f1 k = if k = 0 then 0 else if k % 3 = 1 then 1 else if k % 3 = 2 then 5 else 2 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk4 : k < 4
      · have hkCases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
        rcases hkCases with rfl | rfl | rfl | rfl
        · have h := SequenceMachineLib.rec_of_lt ([0, 1, 5, 2] : List ℕ) (fun n f1 => Nat.gcd 10 (f1 (n - 3))) (show (0 : ℕ) < ([0, 1, 5, 2] : List ℕ).length by decide)
          simpa [P10619874717274406895.f1] using h
        · have h := SequenceMachineLib.rec_of_lt ([0, 1, 5, 2] : List ℕ) (fun n f1 => Nat.gcd 10 (f1 (n - 3))) (show (1 : ℕ) < ([0, 1, 5, 2] : List ℕ).length by decide)
          simpa [P10619874717274406895.f1] using h
        · have h := SequenceMachineLib.rec_of_lt ([0, 1, 5, 2] : List ℕ) (fun n f1 => Nat.gcd 10 (f1 (n - 3))) (show (2 : ℕ) < ([0, 1, 5, 2] : List ℕ).length by decide)
          simpa [P10619874717274406895.f1] using h
        · have h := SequenceMachineLib.rec_of_lt ([0, 1, 5, 2] : List ℕ) (fun n f1 => Nat.gcd 10 (f1 (n - 3))) (show (3 : ℕ) < ([0, 1, 5, 2] : List ℕ).length by decide)
          simpa [P10619874717274406895.f1] using h
      · have hk : 4 ≤ k := by omega
        have hstep : P10619874717274406895.f1 k = Nat.gcd 10 (P10619874717274406895.f1 (k - 3)) := by
          have h := SequenceMachineLib.rec_of_le ([0, 1, 5, 2] : List ℕ) (fun n f1 => Nat.gcd 10 (f1 (n - 3))) (show ([0, 1, 5, 2] : List ℕ).length ≤ k by simp only [List.length_cons, List.length_nil]; omega)
          have hlt : k - 3 < k := by omega
          simpa [hlt, P10619874717274406895.f1] using h
        have hprev := ih (k - 3) (by omega)
        have hk0 : k ≠ 0 := by omega
        have hk30 : k - 3 ≠ 0 := by omega
        have hmod : (k - 3) % 3 = k % 3 := by omega
        rw [hstep, hprev]
        by_cases h1 : k % 3 = 1
        · have h1' : (k - 3) % 3 = 1 := by omega
          rw [if_neg hk0, if_pos h1, if_neg hk30, if_pos h1']
          decide
        · by_cases h2 : k % 3 = 2
          · have h2' : (k - 3) % 3 = 2 := by omega
            have h1' : (k - 3) % 3 ≠ 1 := by omega
            rw [if_neg hk0, if_neg h1, if_pos h2, if_neg hk30, if_neg h1', if_pos h2']
            decide
          · have h1' : (k - 3) % 3 ≠ 1 := by omega
            have h2' : (k - 3) % 3 ≠ 2 := by omega
            rw [if_neg hk0, if_neg h1, if_neg h2, if_neg hk30, if_neg h1', if_neg h2']
            decide
  have hdiff : ∀ k, P10619874717274406895.a (k + 1) = P10619874717274406895.a k + P10619874717274406895.f1 (k + 1) := by
    intro k
    simp [P10619874717274406895.a, Finset.sum_range_succ]
  have key : ∀ m, (P10619874717274406895.a m : ℤ) = A047394.P528486563902415208.a m := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases hm4 : m < 4
      · have hmCases : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
        rcases hmCases with rfl | rfl | rfl | rfl
        · have hb : A047394.P528486563902415208.a 0 = 0 := by
            have h := SequenceMachineLib.rec_of_lt ([0, 1, 6, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (show (0 : ℕ) < ([0, 1, 6, 8] : List ℤ).length by decide)
            simpa [A047394.P528486563902415208.a] using h
          have ha : P10619874717274406895.a 0 = 0 := by simp [P10619874717274406895.a, Finset.sum_range_succ, hf]
          rw [ha, hb]
          simp
        · have hb : A047394.P528486563902415208.a 1 = 1 := by
            have h := SequenceMachineLib.rec_of_lt ([0, 1, 6, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (show (1 : ℕ) < ([0, 1, 6, 8] : List ℤ).length by decide)
            simpa [A047394.P528486563902415208.a] using h
          have ha : P10619874717274406895.a 1 = 1 := by simp [P10619874717274406895.a, Finset.sum_range_succ, hf]
          rw [ha, hb]
          simp
        · have hb : A047394.P528486563902415208.a 2 = 6 := by
            have h := SequenceMachineLib.rec_of_lt ([0, 1, 6, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (show (2 : ℕ) < ([0, 1, 6, 8] : List ℤ).length by decide)
            simpa [A047394.P528486563902415208.a] using h
          have ha : P10619874717274406895.a 2 = 6 := by simp [P10619874717274406895.a, Finset.sum_range_succ, hf]
          rw [ha, hb]
          simp
        · have hb : A047394.P528486563902415208.a 3 = 8 := by
            have h := SequenceMachineLib.rec_of_lt ([0, 1, 6, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (show (3 : ℕ) < ([0, 1, 6, 8] : List ℤ).length by decide)
            simpa [A047394.P528486563902415208.a] using h
          have ha : P10619874717274406895.a 3 = 8 := by simp [P10619874717274406895.a, Finset.sum_range_succ, hf]
          rw [ha, hb]
          simp
      · have hm : 4 ≤ m := by omega
        have hbstep : A047394.P528486563902415208.a m = A047394.P528486563902415208.a (m - 1) + A047394.P528486563902415208.a (m - 3) - A047394.P528486563902415208.a (m - 4) := by
          have h := SequenceMachineLib.rec_of_le ([0, 1, 6, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (show ([0, 1, 6, 8] : List ℤ).length ≤ m by simp only [List.length_cons, List.length_nil]; omega)
          have h1 : m - 1 < m := by omega
          have h3 : m - 3 < m := by omega
          have h4 : m - 4 < m := by omega
          simpa [h1, h3, h4, A047394.P528486563902415208.a] using h
        have hfeq : P10619874717274406895.f1 m = P10619874717274406895.f1 (m - 3) := by
          rw [hf m, hf (m - 3)]
          have hm0 : m ≠ 0 := by omega
          have hm30 : m - 3 ≠ 0 := by omega
          by_cases h1 : m % 3 = 1
          · have h1' : (m - 3) % 3 = 1 := by omega
            rw [if_neg hm0, if_pos h1, if_neg hm30, if_pos h1']
          · by_cases h2 : m % 3 = 2
            · have h2' : (m - 3) % 3 = 2 := by omega
              have h1' : (m - 3) % 3 ≠ 1 := by omega
              rw [if_neg hm0, if_neg h1, if_pos h2, if_neg hm30, if_neg h1', if_pos h2']
            · have h1' : (m - 3) % 3 ≠ 1 := by omega
              have h2' : (m - 3) % 3 ≠ 2 := by omega
              rw [if_neg hm0, if_neg h1, if_neg h2, if_neg hm30, if_neg h1', if_neg h2']
        have hd1 : P10619874717274406895.a m = P10619874717274406895.a (m - 1) + P10619874717274406895.f1 m := by
          have h := hdiff (m - 1)
          have he : m - 1 + 1 = m := by omega
          rw [he] at h
          exact h
        have hd2 : P10619874717274406895.a (m - 3) = P10619874717274406895.a (m - 4) + P10619874717274406895.f1 (m - 3) := by
          have h := hdiff (m - 4)
          have he : m - 4 + 1 = m - 3 := by omega
          rw [he] at h
          exact h
        have hd1z : (P10619874717274406895.a m : ℤ) = (P10619874717274406895.a (m - 1) : ℤ) + (P10619874717274406895.f1 m : ℤ) := by exact_mod_cast hd1
        have hd2z : (P10619874717274406895.a (m - 3) : ℤ) = (P10619874717274406895.a (m - 4) : ℤ) + (P10619874717274406895.f1 (m - 3) : ℤ) := by exact_mod_cast hd2
        have hfz : (P10619874717274406895.f1 m : ℤ) = (P10619874717274406895.f1 (m - 3) : ℤ) := by exact_mod_cast hfeq
        rw [hbstep, ← ih (m - 1) (by omega), ← ih (m - 3) (by omega), ← ih (m - 4) (by omega), hd1z, hd2z, hfz]
        ring
  rw [key n]
  simp [A047394]
