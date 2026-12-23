import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `round(7/3*n)` -/
theorem A047386.P8033225161039315241.correct : A047386.P8033225161039315241.Spec := by
  have hfloor : ∀ (m : ℤ) (q : ℚ), 0 ≤ q → q < 1 → ⌊(m : ℚ) + q⌋ = m := by
    intro m q hq0 hq1
    rw [Int.floor_eq_iff]
    constructor
    · linarith
    · linarith
  have hc : ∀ m : ℕ, A047386.P8033225161039315241.a m =
      ⌊(7 : ℚ) / 3 * (m : ℚ) + 1 / 2⌋ := by
    intro m
    unfold A047386.P8033225161039315241.a
    simp only [SequenceMachineLib.memo_apply]
    unfold SequenceMachineLib.roundAway
    rw [if_pos (by positivity)]
  have h0 : ∀ k : ℕ, A047386.P8033225161039315241.a (3 * k) = 7 * (k : ℤ) := by
    intro k
    rw [hc]
    have e : (7 : ℚ) / 3 * ((3 * k : ℕ) : ℚ) + 1 / 2 =
        (↑(7 * (k : ℤ)) : ℚ) + 1 / 2 := by
      push_cast
      ring
    rw [e]
    exact hfloor (7 * (k : ℤ)) (1 / 2 : ℚ) (by norm_num) (by norm_num)
  have h1 : ∀ k : ℕ, A047386.P8033225161039315241.a (3 * k + 1) =
      7 * (k : ℤ) + 2 := by
    intro k
    rw [hc]
    have e : (7 : ℚ) / 3 * ((3 * k + 1 : ℕ) : ℚ) + 1 / 2 =
        (↑(7 * (k : ℤ) + 2) : ℚ) + 5 / 6 := by
      push_cast
      ring
    rw [e]
    exact hfloor (7 * (k : ℤ) + 2) (5 / 6 : ℚ) (by norm_num) (by norm_num)
  have h2 : ∀ k : ℕ, A047386.P8033225161039315241.a (3 * k + 2) =
      7 * (k : ℤ) + 5 := by
    intro k
    rw [hc]
    have e : (7 : ℚ) / 3 * ((3 * k + 2 : ℕ) : ℚ) + 1 / 2 =
        (↑(7 * (k : ℤ) + 5) : ℚ) + 1 / 6 := by
      push_cast
      ring
    rw [e]
    exact hfloor (7 * (k : ℤ) + 5) (1 / 6 : ℚ) (by norm_num) (by norm_num)
  have hrec_c : ∀ n : ℕ, 4 ≤ n →
      A047386.P8033225161039315241.a n =
        A047386.P8033225161039315241.a (n - 1) +
          A047386.P8033225161039315241.a (n - 3) -
          A047386.P8033225161039315241.a (n - 4) := by
    intro n hn
    obtain ⟨k, r, hr, hnk⟩ : ∃ k r : ℕ, r < 3 ∧ n = 3 * k + r := by
      refine ⟨n / 3, n % 3, Nat.mod_lt _ (by norm_num), ?_⟩
      omega
    interval_cases r
    · obtain ⟨k', hk⟩ : ∃ k' : ℕ, k = k' + 2 := ⟨k - 2, by omega⟩
      subst hk
      subst hnk
      simp only [add_zero]
      have e1 : 3 * (k' + 2) - 1 = 3 * (k' + 1) + 2 := by omega
      have e3 : 3 * (k' + 2) - 3 = 3 * (k' + 1) := by omega
      have e4 : 3 * (k' + 2) - 4 = 3 * k' + 2 := by omega
      rw [e1, e3, e4, h0 (k' + 2), h2 (k' + 1), h0 (k' + 1), h2 k']
      push_cast
      ring
    · obtain ⟨k', hk⟩ : ∃ k' : ℕ, k = k' + 1 := ⟨k - 1, by omega⟩
      subst hk
      subst hnk
      have e1 : 3 * (k' + 1) + 1 - 1 = 3 * (k' + 1) := by omega
      have e3 : 3 * (k' + 1) + 1 - 3 = 3 * k' + 1 := by omega
      have e4 : 3 * (k' + 1) + 1 - 4 = 3 * k' := by omega
      rw [e1, e3, e4, h1 (k' + 1), h0 (k' + 1), h1 k', h0 k']
      push_cast
      ring
    · obtain ⟨k', hk⟩ : ∃ k' : ℕ, k = k' + 1 := ⟨k - 1, by omega⟩
      subst hk
      subst hnk
      have e1 : 3 * (k' + 1) + 2 - 1 = 3 * (k' + 1) + 1 := by omega
      have e3 : 3 * (k' + 1) + 2 - 3 = 3 * k' + 2 := by omega
      have e4 : 3 * (k' + 1) + 2 - 4 = 3 * k' + 1 := by omega
      rw [e1, e3, e4, h2 (k' + 1), h1 (k' + 1), h2 k', h1 k']
      push_cast
      ring
  have hb0 : A047386.P2577178386288031813.a 0 = 0 := by
    unfold A047386.P2577178386288031813.a
    rw [SequenceMachineLib.rec_of_lt ([0, 2, 5, 7] : List ℤ) _ (by decide)]; rfl
  have hb1 : A047386.P2577178386288031813.a 1 = 2 := by
    unfold A047386.P2577178386288031813.a
    rw [SequenceMachineLib.rec_of_lt ([0, 2, 5, 7] : List ℤ) _ (by decide)]; rfl
  have hb2 : A047386.P2577178386288031813.a 2 = 5 := by
    unfold A047386.P2577178386288031813.a
    rw [SequenceMachineLib.rec_of_lt ([0, 2, 5, 7] : List ℤ) _ (by decide)]; rfl
  have hb3 : A047386.P2577178386288031813.a 3 = 7 := by
    unfold A047386.P2577178386288031813.a
    rw [SequenceMachineLib.rec_of_lt ([0, 2, 5, 7] : List ℤ) _ (by decide)]; rfl
  have main : ∀ n : ℕ, A047386.P8033225161039315241.a n =
      A047386.P2577178386288031813.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n IH =>
      by_cases hn : n < 4
      · interval_cases n
        · rw [hb0]
          simpa using h0 0
        · rw [hb1]
          simpa using h1 0
        · rw [hb2]
          simpa using h2 0
        · rw [hb3]
          simpa using h0 1
      · have hn4 : 4 ≤ n := by omega
        have hb : A047386.P2577178386288031813.a n =
            A047386.P2577178386288031813.a (n - 1) +
              A047386.P2577178386288031813.a (n - 3) -
              A047386.P2577178386288031813.a (n - 4) := by
          unfold A047386.P2577178386288031813.a
          rw [SequenceMachineLib.rec_of_le ([0, 2, 5, 7] : List ℤ) _
            (by simpa using hn4)]
          simp [show n - 1 < n by omega, show n - 3 < n by omega,
            show n - 4 < n by omega]
        rw [hb, ← IH (n - 1) (by omega), ← IH (n - 3) (by omega),
          ← IH (n - 4) (by omega)]
        exact hrec_c n hn4
  intro n
  show A047386.P8033225161039315241.a n =
    A047386.P2577178386288031813.a n
  exact main n
