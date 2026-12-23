import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[and(3, abs(2-(n+1)²))]` -/
theorem A047219.P1079424081600192254.correct : A047219.P1079424081600192254.Spec := by
  intro n
  have hmask : ∀ k a : ℕ, Nat.land (2 ^ k - 1) a = a % 2 ^ k := by
    intro k a
    apply Nat.eq_of_testBit_eq
    intro i
    simp [Nat.testBit_land, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow]
  have hland3 : ∀ N : ℕ, Nat.land 3 N = N % 4 := by
    intro N
    exact hmask 2 N
  have hcast : ∀ N : ℕ, Int.land 3 (N : ℤ) = ((Nat.land 3 N : ℕ) : ℤ) := by
    intro N
    rfl
  have hf0 : P1079424081600192254.f1 0 = 1 := by
    decide
  have hf_odd : ∀ k : ℕ, P1079424081600192254.f1 (2 * k + 1) = 2 := by
    intro k
    have hk : (0 : ℤ) ≤ (k : ℤ) := by exact_mod_cast Nat.zero_le k
    have hN : |(2 : ℤ) - (((2 * k + 1 : ℕ) : ℤ) + 1) ^ 2| = ((4 * k ^ 2 + 8 * k + 2 : ℕ) : ℤ) := by
      have hle : (2 : ℤ) - (((2 * k + 1 : ℕ) : ℤ) + 1) ^ 2 ≤ 0 := by
        push_cast
        nlinarith [sq_nonneg (k : ℤ), hk]
      rw [abs_of_nonpos hle]
      push_cast
      ring
    have hmod : (4 * k ^ 2 + 8 * k + 2) % 4 = 2 := by omega
    simp only [P1079424081600192254.f1, SequenceMachineLib.memo_apply]
    rw [hN, hcast, hland3, hmod]
    norm_num
  have hf_even : ∀ k : ℕ, P1079424081600192254.f1 (2 * k + 2) = 3 := by
    intro k
    have hk : (0 : ℤ) ≤ (k : ℤ) := by exact_mod_cast Nat.zero_le k
    have hN : |(2 : ℤ) - (((2 * k + 2 : ℕ) : ℤ) + 1) ^ 2| = ((4 * k ^ 2 + 12 * k + 7 : ℕ) : ℤ) := by
      have hle : (2 : ℤ) - (((2 * k + 2 : ℕ) : ℤ) + 1) ^ 2 ≤ 0 := by
        push_cast
        nlinarith [sq_nonneg (k : ℤ), hk]
      rw [abs_of_nonpos hle]
      push_cast
      ring
    have hmod : (4 * k ^ 2 + 12 * k + 7) % 4 = 3 := by omega
    simp only [P1079424081600192254.f1, SequenceMachineLib.memo_apply]
    rw [hN, hcast, hland3, hmod]
    norm_num
  have hf1 : P1079424081600192254.f1 1 = 2 := hf_odd 0
  have ha_succ : ∀ n : ℕ, P1079424081600192254.a (n + 1) = P1079424081600192254.a n + P1079424081600192254.f1 (n + 1) := by
    intro n
    simp only [P1079424081600192254.a, SequenceMachineLib.memo_apply]
    rw [Finset.sum_range_succ]
  have ha0 : P1079424081600192254.a 0 = 1 := by
    simp only [P1079424081600192254.a, SequenceMachineLib.memo_apply]
    rw [Finset.sum_range_succ, Finset.sum_range_zero, hf0]
    norm_num
  have ha1 : P1079424081600192254.a 1 = 3 := by
    simp only [P1079424081600192254.a, SequenceMachineLib.memo_apply]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, hf0, hf1]
    norm_num
  have ha : ∀ k : ℕ, P1079424081600192254.a (2 * k) = 1 + 5 * (k : ℤ) ∧ P1079424081600192254.a (2 * k + 1) = 3 + 5 * (k : ℤ) := by
    intro k
    induction k with
    | zero =>
      exact ⟨ha0, ha1⟩
    | succ k ih =>
      have ha_even : P1079424081600192254.a (2 * (k + 1)) = 1 + 5 * ((k + 1 : ℕ) : ℤ) := by
        have step : P1079424081600192254.a (2 * (k + 1)) = P1079424081600192254.a (2 * k + 1) + P1079424081600192254.f1 (2 * k + 2) := by
          have h := ha_succ (2 * k + 1)
          have e1 : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
          have e2 : 2 * k + 2 = (2 * k + 1) + 1 := by ring
          rw [e1, e2]
          exact h
        rw [step, ih.2, hf_even k]
        push_cast
        ring
      have ha_odd : P1079424081600192254.a (2 * (k + 1) + 1) = 3 + 5 * ((k + 1 : ℕ) : ℤ) := by
        have step : P1079424081600192254.a (2 * (k + 1) + 1) = P1079424081600192254.a (2 * (k + 1)) + P1079424081600192254.f1 (2 * (k + 1) + 1) := ha_succ (2 * (k + 1))
        rw [step, ha_even, hf_odd (k + 1)]
        push_cast
        ring
      exact ⟨ha_even, ha_odd⟩
  have hrec : ∀ n : ℕ, 2 ≤ n → P1237294872039489274.a n = P1237294872039489274.a (n - 2) + 5 := by
    intro n hn
    have hlen : ([1, 3] : List ℕ).length ≤ n := by simpa using hn
    have h := SequenceMachineLib.rec_of_le ([1, 3] : List ℕ) (fun n a => a (n - 2) + 5) (n := n) hlen
    have hlt : n - 2 < n := by omega
    simp only [P1237294872039489274.a]
    rw [h]
    dsimp only
    rw [if_pos hlt]
  have hb0 : P1237294872039489274.a 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 3] : List ℕ) (fun n a => a (n - 2) + 5) (n := 0) (by simp)
    simp only [P1237294872039489274.a]
    rw [h]
    decide
  have hb1 : P1237294872039489274.a 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 3] : List ℕ) (fun n a => a (n - 2) + 5) (n := 1) (by simp)
    simp only [P1237294872039489274.a]
    rw [h]
    decide
  have hb : ∀ k : ℕ, P1237294872039489274.a (2 * k) = 1 + 5 * k ∧ P1237294872039489274.a (2 * k + 1) = 3 + 5 * k := by
    intro k
    induction k with
    | zero =>
      exact ⟨hb0, hb1⟩
    | succ k ih =>
      have hb_even : P1237294872039489274.a (2 * (k + 1)) = 1 + 5 * (k + 1) := by
        have step : P1237294872039489274.a (2 * (k + 1)) = P1237294872039489274.a (2 * k) + 5 := by
          have h := hrec (2 * (k + 1)) (by omega)
          have e : 2 * (k + 1) - 2 = 2 * k := by omega
          rw [e] at h
          exact h
        rw [step, ih.1]
        ring
      have hb_odd : P1237294872039489274.a (2 * (k + 1) + 1) = 3 + 5 * (k + 1) := by
        have step : P1237294872039489274.a (2 * (k + 1) + 1) = P1237294872039489274.a (2 * k + 1) + 5 := by
          have h := hrec (2 * (k + 1) + 1) (by omega)
          have e : 2 * (k + 1) + 1 - 2 = 2 * k + 1 := by omega
          rw [e] at h
          exact h
        rw [step, ih.2]
        ring
      exact ⟨hb_even, hb_odd⟩
  have hR : A047219 (n + 1) = ((P1237294872039489274.a n : ℕ) : ℤ) := by
    simp only [A047219, Nat.add_sub_cancel]
  obtain ⟨k, hk | hk⟩ : ∃ k, n = 2 * k ∨ n = 2 * k + 1 := by
    refine ⟨n / 2, ?_⟩
    have hmod : n % 2 < 2 := Nat.mod_lt n (by norm_num)
    have hdm := Nat.div_add_mod n 2
    omega
  · subst hk
    rw [hR, (ha k).1, (hb k).1]
    push_cast
    ring
  · subst hk
    rw [hR, (ha k).2, (hb k).2]
    push_cast
    ring
