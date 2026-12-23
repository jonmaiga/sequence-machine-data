import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `2*round(2*n/3)+n+2` -/
theorem A047323.P1774137769845793588.correct : A047323.P1774137769845793588.Spec := by
  have hr0 : ∀ k : ℕ, SequenceMachineLib.roundAway (2 * (((3 * k : ℕ) : ℚ) / 3)) = 2 * (k : ℤ) := by
    intro k
    unfold SequenceMachineLib.roundAway
    rw [if_pos (by positivity)]
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  have hr1 : ∀ k : ℕ, SequenceMachineLib.roundAway (2 * (((3 * k + 1 : ℕ) : ℚ) / 3)) = 2 * (k : ℤ) + 1 := by
    intro k
    unfold SequenceMachineLib.roundAway
    rw [if_pos (by positivity)]
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  have hr2 : ∀ k : ℕ, SequenceMachineLib.roundAway (2 * (((3 * k + 2 : ℕ) : ℚ) / 3)) = 2 * (k : ℤ) + 1 := by
    intro k
    unfold SequenceMachineLib.roundAway
    rw [if_pos (by positivity)]
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  have hlen : ([2, 5, 6, 9] : List ℤ).length = 4 := rfl
  have hb0 : A047323.P3537083881865610159.a 0 = 2 := by
    unfold A047323.P3537083881865610159.a
    exact SequenceMachineLib.rec_of_lt ([2, 5, 6, 9] : List ℤ) _ (by decide)
  have hb1 : A047323.P3537083881865610159.a 1 = 5 := by
    unfold A047323.P3537083881865610159.a
    exact SequenceMachineLib.rec_of_lt ([2, 5, 6, 9] : List ℤ) _ (by decide)
  have hb2 : A047323.P3537083881865610159.a 2 = 6 := by
    unfold A047323.P3537083881865610159.a
    exact SequenceMachineLib.rec_of_lt ([2, 5, 6, 9] : List ℤ) _ (by decide)
  have hb3 : A047323.P3537083881865610159.a 3 = 9 := by
    unfold A047323.P3537083881865610159.a
    exact SequenceMachineLib.rec_of_lt ([2, 5, 6, 9] : List ℤ) _ (by decide)
  have hrec : ∀ m : ℕ, 4 ≤ m →
      A047323.P3537083881865610159.a m =
        A047323.P3537083881865610159.a (m - 1) +
        A047323.P3537083881865610159.a (m - 3) -
        A047323.P3537083881865610159.a (m - 4) := by
    intro m hm
    have hm1 : m - 1 < m := by omega
    have hm3 : m - 3 < m := by omega
    have hm4 : m - 4 < m := by omega
    unfold A047323.P3537083881865610159.a
    rw [SequenceMachineLib.rec_of_le _ _ (by omega)]
    simp [hm1, hm3, hm4]
  have hb4 : A047323.P3537083881865610159.a 4 = 12 := by
    rw [hrec 4 (by norm_num)]
    show A047323.P3537083881865610159.a 3 +
      A047323.P3537083881865610159.a 1 -
      A047323.P3537083881865610159.a 0 = 12
    rw [hb3, hb1, hb0]; norm_num
  have hb5 : A047323.P3537083881865610159.a 5 = 13 := by
    rw [hrec 5 (by norm_num)]
    show A047323.P3537083881865610159.a 4 +
      A047323.P3537083881865610159.a 2 -
      A047323.P3537083881865610159.a 1 = 13
    rw [hb4, hb2, hb1]; norm_num
  have hA : ∀ k : ℕ,
      A047323.P3537083881865610159.a (3 * k + 6) =
        A047323.P3537083881865610159.a (3 * k + 5) +
        A047323.P3537083881865610159.a (3 * k + 3) -
        A047323.P3537083881865610159.a (3 * k + 2) := by
    intro k
    have h := hrec (3 * k + 6) (by omega)
    have e1 : 3 * k + 6 - 1 = 3 * k + 5 := by omega
    have e3 : 3 * k + 6 - 3 = 3 * k + 3 := by omega
    have e4 : 3 * k + 6 - 4 = 3 * k + 2 := by omega
    rw [e1, e3, e4] at h
    exact h
  have hB : ∀ k : ℕ,
      A047323.P3537083881865610159.a (3 * k + 7) =
        A047323.P3537083881865610159.a (3 * k + 6) +
        A047323.P3537083881865610159.a (3 * k + 4) -
        A047323.P3537083881865610159.a (3 * k + 3) := by
    intro k
    have h := hrec (3 * k + 7) (by omega)
    have e1 : 3 * k + 7 - 1 = 3 * k + 6 := by omega
    have e3 : 3 * k + 7 - 3 = 3 * k + 4 := by omega
    have e4 : 3 * k + 7 - 4 = 3 * k + 3 := by omega
    rw [e1, e3, e4] at h
    exact h
  have hC : ∀ k : ℕ,
      A047323.P3537083881865610159.a (3 * k + 8) =
        A047323.P3537083881865610159.a (3 * k + 7) +
        A047323.P3537083881865610159.a (3 * k + 5) -
        A047323.P3537083881865610159.a (3 * k + 4) := by
    intro k
    have h := hrec (3 * k + 8) (by omega)
    have e1 : 3 * k + 8 - 1 = 3 * k + 7 := by omega
    have e3 : 3 * k + 8 - 3 = 3 * k + 5 := by omega
    have e4 : 3 * k + 8 - 4 = 3 * k + 4 := by omega
    rw [e1, e3, e4] at h
    exact h
  have hpair : ∀ k : ℕ,
      (A047323.P3537083881865610159.a (3 * k) = 7 * (k : ℤ) + 2 ∧
        A047323.P3537083881865610159.a (3 * k + 1) = 7 * (k : ℤ) + 5 ∧
        A047323.P3537083881865610159.a (3 * k + 2) = 7 * (k : ℤ) + 6) ∧
      (A047323.P3537083881865610159.a (3 * (k + 1)) = 7 * ((k + 1 : ℕ) : ℤ) + 2 ∧
        A047323.P3537083881865610159.a (3 * (k + 1) + 1) = 7 * ((k + 1 : ℕ) : ℤ) + 5 ∧
        A047323.P3537083881865610159.a (3 * (k + 1) + 2) = 7 * ((k + 1 : ℕ) : ℤ) + 6) := by
    intro k
    induction k with
    | zero =>
      refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
      · simpa using hb0
      · simpa using hb1
      · simpa using hb2
      · simpa using hb3
      · simpa using hb4
      · simpa using hb5
    | succ k ih =>
      obtain ⟨ihk, ihnext⟩ := ih
      obtain ⟨ih0, ih1, ih2⟩ := ihk
      obtain ⟨ih3, ih4, ih5⟩ := ihnext
      have e3 : 3 * (k + 1) = 3 * k + 3 := by ring
      rw [e3] at ih3
      have e4 : 3 * (k + 1) + 1 = 3 * k + 4 := by ring
      rw [e4] at ih4
      have e5 : 3 * (k + 1) + 2 = 3 * k + 5 := by ring
      rw [e5] at ih5
      have t0 : A047323.P3537083881865610159.a (3 * k + 6) =
          7 * ((k + 1 + 1 : ℕ) : ℤ) + 2 := by
        rw [hA k, ih5, ih3, ih2]
        push_cast
        ring
      have t1 : A047323.P3537083881865610159.a (3 * k + 7) =
          7 * ((k + 1 + 1 : ℕ) : ℤ) + 5 := by
        rw [hB k, t0, ih4, ih3]
        push_cast
        ring
      have t2 : A047323.P3537083881865610159.a (3 * k + 8) =
          7 * ((k + 1 + 1 : ℕ) : ℤ) + 6 := by
        rw [hC k, t1, ih5, ih4]
        push_cast
        ring
      refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
      · have e : 3 * (k + 1) = 3 * k + 3 := by ring
        rw [e]; exact ih3
      · have e : 3 * (k + 1) + 1 = 3 * k + 4 := by ring
        rw [e]; exact ih4
      · have e : 3 * (k + 1) + 2 = 3 * k + 5 := by ring
        rw [e]; exact ih5
      · have e : 3 * (k + 1 + 1) = 3 * k + 6 := by ring
        rw [e]; exact t0
      · have e : 3 * (k + 1 + 1) + 1 = 3 * k + 7 := by ring
        rw [e]; exact t1
      · have e : 3 * (k + 1 + 1) + 2 = 3 * k + 8 := by ring
        rw [e]; exact t2
  have htriple : ∀ k : ℕ,
      A047323.P3537083881865610159.a (3 * k) = 7 * (k : ℤ) + 2 ∧
        A047323.P3537083881865610159.a (3 * k + 1) = 7 * (k : ℤ) + 5 ∧
        A047323.P3537083881865610159.a (3 * k + 2) = 7 * (k : ℤ) + 6 := by
    intro k
    exact (hpair k).1
  have hformula : ∀ n : ℕ,
      A047323.P3537083881865610159.a n =
        2 * SequenceMachineLib.roundAway (2 * ((n : ℚ) / 3)) + ((n : ℤ) + 2) := by
    intro n
    obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 3 ∧ n = 3 * k + r := by
      refine ⟨n / 3, n % 3, Nat.mod_lt _ (by norm_num), ?_⟩
      have h := Nat.div_add_mod n 3
      omega
    interval_cases r
    · have ht := (htriple k).1
      simp only [add_zero]
      rw [ht, hr0 k]
      push_cast
      ring
    · have ht := (htriple k).2.1
      rw [ht, hr1 k]
      push_cast
      ring
    · have ht := (htriple k).2.2
      rw [ht, hr2 k]
      push_cast
      ring
  intro n
  have hP : A047323.P1774137769845793588.a n =
      2 * SequenceMachineLib.roundAway (2 * ((n : ℚ) / 3)) + ((n : ℤ) + 2) := by
    simp only [A047323.P1774137769845793588.a, SequenceMachineLib.memo_apply]
  have hR : A047323 (n + 1) = A047323.P3537083881865610159.a n := by
    simp [A047323]
  rw [hP, hR]
  exact (hformula n).symm
