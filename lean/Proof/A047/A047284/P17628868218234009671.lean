import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `or(1, comp[or(3, n)])+n+1` -/
theorem A047284.P17628868218234009671.correct : A047284.P17628868218234009671.Spec := by
  intro n
  classical
  have hlor : ∀ j : ℕ, Nat.lor 1 j = j + (1 - j % 2) := by
    intro j
    apply Nat.eq_of_testBit_eq
    intro i
    rw [show Nat.lor 1 j = 1 ||| j from rfl, Nat.testBit_lor]
    cases i with
    | zero =>
      by_cases hj : j % 2 = 0
      · simp [Nat.testBit_zero, hj]
        omega
      · have hj1 : j % 2 = 1 := by omega
        simp [Nat.testBit_zero, hj1]
    | succ i =>
      have hdiv : (j + (1 - j % 2)) / 2 = j / 2 := by omega
      have hd1 : (1 : ℕ) / 2 = 0 := rfl
      simp only [Nat.testBit_succ, hdiv, hd1]
      simp
  have hlor3 : ∀ j : ℕ, Nat.lor 3 j = 3 + 4 * (j / 4) := by
    intro j
    apply Nat.eq_of_testBit_eq
    intro i
    rw [show Nat.lor 3 j = 3 ||| j from rfl]
    cases i with
    | zero =>
      rw [Nat.testBit_lor]
      have h3 : Nat.testBit 3 0 = true := by decide
      simp only [h3, Bool.true_or]
      have hodd : (3 + 4 * (j / 4)) % 2 = 1 := by omega
      simp [Nat.testBit_zero, hodd]
    | succ i =>
      cases i with
      | zero =>
        rw [Nat.testBit_lor]
        have h3 : Nat.testBit 3 1 = true := by decide
        have hdiv : (3 + 4 * (j / 4)) / 2 = 1 + 2 * (j / 4) := by omega
        have hodd : (1 + 2 * (j / 4)) % 2 = 1 := by omega
        simp only [h3, Bool.true_or, Nat.testBit_succ, hdiv]
        simp [Nat.testBit_zero, hodd]
      | succ i =>
        rw [Nat.testBit_lor]
        have h3f : Nat.testBit 3 (Nat.succ (Nat.succ i)) = false := by
          rw [Nat.testBit_succ, Nat.testBit_succ]
          simp
        have hdivR : (3 + 4 * (j / 4)) / 2 / 2 = j / 4 := by omega
        have hdivJ : j / 2 / 2 = j / 4 := by omega
        simp only [h3f, Bool.false_or, Nat.testBit_succ, hdivR, hdivJ]
  have hf1 : ∀ j : ℕ, P17628868218234009671.f1 j = Nat.lor 3 j := by
    intro j
    simp only [P17628868218234009671.f1, SequenceMachineLib.memo_apply]
  have hp_iff : ∀ x : ℕ, (∀ j, P17628868218234009671.f1 j ≠ x) ↔ x % 4 ≠ 3 := by
    intro x
    constructor
    · intro h hx
      apply h x
      rw [hf1, hlor3 x]
      omega
    · intro hx j
      rw [hf1]
      intro heq
      have hmod : (Nat.lor 3 j) % 4 = 3 := by
        rw [hlor3]
        omega
      rw [heq] at hmod
      exact hx hmod
  have hcount : ∀ m : ℕ,
      Nat.count (fun x => ∀ j, P17628868218234009671.f1 j ≠ x) m = m - m / 4 := by
    intro m
    induction m with
    | zero => rfl
    | succ m IH =>
      rw [Nat.count_succ, IH]
      by_cases hm : m % 4 = 3
      · have hpm : ¬ ∀ j, P17628868218234009671.f1 j ≠ m :=
          fun hp => (hp_iff m).mp hp hm
        rw [if_neg hpm]
        omega
      · have hpm : ∀ j, P17628868218234009671.f1 j ≠ m := (hp_iff m).mpr hm
        rw [if_pos hpm]
        omega
  have hnth : ∀ k : ℕ,
      Nat.nth (fun x => ∀ j, P17628868218234009671.f1 j ≠ x) k = k + k / 3 := by
    intro k
    have hpCk : ∀ j, P17628868218234009671.f1 j ≠ (k + k / 3) :=
      (hp_iff _).mpr (by omega)
    have hcountCk : Nat.count (fun x => ∀ j, P17628868218234009671.f1 j ≠ x)
        (k + k / 3) = k := by
      rw [hcount]
      omega
    have h := Nat.nth_count
      (p := fun x => ∀ j, P17628868218234009671.f1 j ≠ x) hpCk
    rw [hcountCk] at h
    exact h
  have ha_eq : ∀ k : ℕ, P17628868218234009671.a k =
      Nat.lor 1 (Nat.nth (fun x => ∀ j, P17628868218234009671.f1 j ≠ x) k) + (k + 1) := by
    intro k
    simp only [P17628868218234009671.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
  have hLnat : ∀ k : ℕ, P17628868218234009671.a k =
      (k + k / 3) + (1 - (k + k / 3) % 2) + (k + 1) := by
    intro k
    rw [ha_eq k, hnth k, hlor]
  have hLz : ∀ k : ℕ, (P17628868218234009671.a k : ℤ) =
      (k : ℤ) + ((k / 3 : ℕ) : ℤ) + (1 - (((k + k / 3) % 2 : ℕ) : ℤ)) + ((k : ℤ) + 1) := by
    intro k
    rw [hLnat k]
    have hle : ((k + k / 3) % 2 : ℕ) ≤ 1 := by omega
    simp only [Nat.cast_add, Nat.cast_sub hle, Nat.cast_one]
  have hb_rec : ∀ m : ℕ, 4 ≤ m →
      P9390719853575627462.a m =
      P9390719853575627462.a (m - 1) + P9390719853575627462.a (m - 3) -
      P9390719853575627462.a (m - 4) := by
    intro m hm
    have hlen : ([2, 3, 6, 9] : List ℤ).length ≤ m := by simpa using hm
    have h := SequenceMachineLib.rec_of_le ([2, 3, 6, 9] : List ℤ)
      (fun m a => a (m - 1) + a (m - 3) - a (m - 4)) hlen
    simp only [P9390719853575627462.a]
    rw [h]
    simp [show m - 1 < m by omega, show m - 3 < m by omega, show m - 4 < m by omega]
  have hb0 : P9390719853575627462.a 0 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 3, 6, 9] : List ℤ)
      (fun m a => a (m - 1) + a (m - 3) - a (m - 4))
      (show 0 < ([2, 3, 6, 9] : List ℤ).length by decide)
    simpa [P9390719853575627462.a] using h
  have hb1 : P9390719853575627462.a 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 3, 6, 9] : List ℤ)
      (fun m a => a (m - 1) + a (m - 3) - a (m - 4))
      (show 1 < ([2, 3, 6, 9] : List ℤ).length by decide)
    simpa [P9390719853575627462.a] using h
  have hb2 : P9390719853575627462.a 2 = 6 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 3, 6, 9] : List ℤ)
      (fun m a => a (m - 1) + a (m - 3) - a (m - 4))
      (show 2 < ([2, 3, 6, 9] : List ℤ).length by decide)
    simpa [P9390719853575627462.a] using h
  have hb3 : P9390719853575627462.a 3 = 9 := by
    have h := SequenceMachineLib.rec_of_lt ([2, 3, 6, 9] : List ℤ)
      (fun m a => a (m - 1) + a (m - 3) - a (m - 4))
      (show 3 < ([2, 3, 6, 9] : List ℤ).length by decide)
    simpa [P9390719853575627462.a] using h
  have key : ∀ k : ℕ, (P17628868218234009671.a k : ℤ) =
      P9390719853575627462.a k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k IH =>
      by_cases hk : k < 4
      · interval_cases k
        · rw [hLz 0, hb0]
          norm_num
        · rw [hLz 1, hb1]
          norm_num
        · rw [hLz 2, hb2]
          norm_num
        · rw [hLz 3, hb3]
          norm_num
      · push_neg at hk
        rw [hb_rec k hk, ← IH (k - 1) (by omega), ← IH (k - 3) (by omega),
          ← IH (k - 4) (by omega), hLz k, hLz (k - 1), hLz (k - 3), hLz (k - 4)]
        have hmodcases : k % 6 = 0 ∨ k % 6 = 1 ∨ k % 6 = 2 ∨ k % 6 = 3 ∨
            k % 6 = 4 ∨ k % 6 = 5 := by omega
        rcases hmodcases with hkc | hkc | hkc | hkc | hkc | hkc <;> omega
  have hR : A047284 (n + 1) = P9390719853575627462.a n := by
    simp only [A047284, Nat.add_sub_cancel]
  rw [hR, key n]
