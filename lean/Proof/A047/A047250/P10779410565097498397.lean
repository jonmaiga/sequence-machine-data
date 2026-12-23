import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `fp[xor(1, n)+n]+n` -/
theorem A047250.P10779410565097498397.correct : A047250.P10779410565097498397.Spec := by
  intro n
  have h_even : ∀ k : ℕ, Nat.xor 1 (2 * k) = 2 * k + 1 := by
    intro k
    apply Nat.eq_of_testBit_eq
    intro i
    change ((1 : ℕ) ^^^ (2 * k)).testBit i = (2 * k + 1).testBit i
    rw [Nat.testBit_xor]
    cases i with
    | zero =>
        have h1 : (2 * k) % 2 = 0 := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        simp [Nat.testBit_zero, Nat.odd_iff, h1, h2]
    | succ i =>
        simp only [Nat.testBit_succ]
        have hd1 : (2 * k) / 2 = k := by omega
        have hd2 : (2 * k + 1) / 2 = k := by omega
        rw [hd1, hd2]
        simp
  have h_odd : ∀ k : ℕ, Nat.xor 1 (2 * k + 1) = 2 * k := by
    intro k
    apply Nat.eq_of_testBit_eq
    intro i
    change ((1 : ℕ) ^^^ (2 * k + 1)).testBit i = (2 * k).testBit i
    rw [Nat.testBit_xor]
    cases i with
    | zero =>
        have h1 : (2 * k + 1) % 2 = 1 := by omega
        have h2 : (2 * k) % 2 = 0 := by omega
        simp [Nat.testBit_zero, Nat.odd_iff, h1, h2]
    | succ i =>
        simp only [Nat.testBit_succ]
        have hd1 : (2 * k + 1) / 2 = k := by omega
        have hd2 : (2 * k) / 2 = k := by omega
        rw [hd1, hd2]
        simp
  have hf1 : ∀ j : ℕ, P10779410565097498397.f1 j = 4 * (j / 2) + 1 := by
    intro j
    simp only [P10779410565097498397.f1, SequenceMachineLib.memo_apply]
    by_cases hj : j % 2 = 0
    · obtain ⟨k, hk⟩ : ∃ k : ℕ, j = 2 * k := ⟨j / 2, by omega⟩
      rw [hk, h_even k]
      have hd : (2 * k) / 2 = k := by omega
      rw [hd]
      omega
    · obtain ⟨k, hk⟩ : ∃ k : ℕ, j = 2 * k + 1 := ⟨j / 2, by omega⟩
      rw [hk, h_odd k]
      have hd : (2 * k + 1) / 2 = k := by omega
      rw [hd]
      omega
  have hm_p : n < P10779410565097498397.f1
      (if n % 4 = 0 then 2 * (n / 4) else 2 * (n / 4) + 2) := by
    rw [hf1]
    by_cases h0 : n % 4 = 0
    · rw [if_pos h0]
      have hd : (2 * (n / 4)) / 2 = n / 4 := by omega
      rw [hd]
      omega
    · rw [if_neg h0]
      have hd : (2 * (n / 4) + 2) / 2 = n / 4 + 1 := by omega
      rw [hd]
      omega
  have hm_not : ∀ j : ℕ,
      j < (if n % 4 = 0 then 2 * (n / 4) else 2 * (n / 4) + 2) →
      ¬ (n < P10779410565097498397.f1 j) := by
    intro j hj hlt
    rw [hf1 j] at hlt
    by_cases h0 : n % 4 = 0
    · rw [if_pos h0] at hj
      omega
    · rw [if_neg h0] at hj
      omega
  have hcount_gen : ∀ k : ℕ, (∀ j : ℕ, j < k →
      ¬ (n < P10779410565097498397.f1 j)) →
      Nat.count (fun j => n < P10779410565097498397.f1 j) k = 0 := by
    intro k
    induction k with
    | zero =>
        intro _
        rfl
    | succ k ih =>
        intro hk
        have hk0 : ∀ j : ℕ, j < k → ¬ (n < P10779410565097498397.f1 j) :=
          fun j hj => hk j (by omega)
        have hkk : ¬ (n < P10779410565097498397.f1 k) := hk k (by omega)
        rw [Nat.count_succ, ih hk0]
        simp [hkk]
  have hcount : Nat.count (fun j => n < P10779410565097498397.f1 j)
      (if n % 4 = 0 then 2 * (n / 4) else 2 * (n / 4) + 2) = 0 :=
    hcount_gen _ hm_not
  have hnth : Nat.nth (fun j => n < P10779410565097498397.f1 j) 0 =
      (if n % 4 = 0 then 2 * (n / 4) else 2 * (n / 4) + 2) := by
    have h := Nat.nth_count (p := fun j => n < P10779410565097498397.f1 j) hm_p
    rw [hcount] at h
    exact h
  have ha : P10779410565097498397.a n =
      (if n % 4 = 0 then 2 * (n / 4) else 2 * (n / 4) + 2) + n := by
    simp only [P10779410565097498397.a, SequenceMachineLib.memo_apply]
    rw [SequenceMachineLib.nth_eq, hnth]
  have hb0 : P17730186097441094621.a 0 = 0 := by
    simpa [P17730186097441094621.a] using
      (SequenceMachineLib.rec_of_lt ([0, 3, 4, 5] : List ℕ)
        (fun n a => a (n - 4) + 6) (n := 0) (by decide))
  have hb1 : P17730186097441094621.a 1 = 3 := by
    simpa [P17730186097441094621.a] using
      (SequenceMachineLib.rec_of_lt ([0, 3, 4, 5] : List ℕ)
        (fun n a => a (n - 4) + 6) (n := 1) (by decide))
  have hb2 : P17730186097441094621.a 2 = 4 := by
    simpa [P17730186097441094621.a] using
      (SequenceMachineLib.rec_of_lt ([0, 3, 4, 5] : List ℕ)
        (fun n a => a (n - 4) + 6) (n := 2) (by decide))
  have hb3 : P17730186097441094621.a 3 = 5 := by
    simpa [P17730186097441094621.a] using
      (SequenceMachineLib.rec_of_lt ([0, 3, 4, 5] : List ℕ)
        (fun n a => a (n - 4) + 6) (n := 3) (by decide))
  have hb : ∀ m : ℕ, P17730186097441094621.a m =
      (if m % 4 = 0 then 2 * (m / 4) else 2 * (m / 4) + 2) + m := by
    intro m
    refine Nat.strong_induction_on m ?_
    intro m ih
    by_cases hm4 : m < 4
    · interval_cases m <;> simp only [hb0, hb1, hb2, hb3] <;> decide
    · have hlen : ([0, 3, 4, 5] : List ℕ).length ≤ m := by
        simp
        omega
      have hBm : P17730186097441094621.a m =
          P17730186097441094621.a (m - 4) + 6 := by
        simp only [P17730186097441094621.a]
        rw [SequenceMachineLib.rec_of_le _ _ hlen]
        simp [show m - 4 < m by omega]
      have ih' := ih (m - 4) (by omega)
      rw [hBm, ih']
      by_cases h0 : m % 4 = 0
      · have h0' : (m - 4) % 4 = 0 := by omega
        have hdiv : (m - 4) / 4 = m / 4 - 1 := by omega
        rw [if_pos h0, if_pos h0', hdiv]
        omega
      · have h0' : ¬ (m - 4) % 4 = 0 := by omega
        have hdiv : (m - 4) / 4 = m / 4 - 1 := by omega
        rw [if_neg h0, if_neg h0', hdiv]
        omega
  have hnat : P10779410565097498397.a n = P17730186097441094621.a n := by
    rw [ha, hb n]
  rw [hnat]
  simp [A047250]
