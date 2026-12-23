import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[7+a(n-2)]` with `a(0)=0, a(1)=6` -/
theorem A047369.P5825430107516875522.correct : A047369.P5825430107516875522.Spec := by
  classical
  intro n
  have hfrec : ∀ k : ℕ, 2 ≤ k →
      A047369.P5825430107516875522.f1 k =
        7 + A047369.P5825430107516875522.f1 (k - 2) := by
    intro k hk
    have hlt : k - 2 < k := by omega
    have h := @SequenceMachineLib.rec_of_le ℕ _ [0, 6]
      (fun n f => 7 + f (n - 2)) k (by simpa using hk)
    simpa [A047369.P5825430107516875522.f1, hlt] using h
  have hf0 : A047369.P5825430107516875522.f1 0 = 0 := by
    simp [A047369.P5825430107516875522.f1, SequenceMachineLib.rec_of_lt]
  have hf1s : A047369.P5825430107516875522.f1 1 = 6 := by
    simp [A047369.P5825430107516875522.f1, SequenceMachineLib.rec_of_lt]
  have hf_pair : ∀ k : ℕ,
      A047369.P5825430107516875522.f1 (2 * k) = 7 * k ∧
      A047369.P5825430107516875522.f1 (2 * k + 1) = 6 + 7 * k := by
    intro k
    induction k with
    | zero => simp [hf0, hf1s]
    | succ k ih =>
        constructor
        · have h := hfrec (2 * (k + 1)) (by omega)
          rw [show 2 * (k + 1) - 2 = 2 * k by omega] at h
          rw [h, ih.1]
          ring
        · have h := hfrec (2 * (k + 1) + 1) (by omega)
          rw [show 2 * (k + 1) + 1 - 2 = 2 * k + 1 by omega] at h
          rw [h, ih.2]
          ring
  have hPg : ∀ m : ℕ, ∀ j : ℕ,
      A047369.P5825430107516875522.f1 j ≠ m + 1 + 2 * (m / 5) := by
    intro m j hj
    rcases Nat.even_or_odd j with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hj2 : j = 2 * k := by omega
      rw [hj2, (hf_pair k).1] at hj
      omega
    · rw [hk, (hf_pair k).2] at hj
      omega
  have hnot0 : ¬ ∀ j : ℕ, A047369.P5825430107516875522.f1 j ≠ 0 := by
    intro hall
    exact hall 0 hf0
  have hcount : ∀ m : ℕ,
      Nat.count (fun x => ∀ j, A047369.P5825430107516875522.f1 j ≠ x)
        (m + 1 + 2 * (m / 5)) = m := by
    intro m
    induction m with
    | zero => simp [Nat.count_succ, hnot0]
    | succ m ih =>
        have hcase : (m + 1) / 5 = m / 5 ∨ (m + 1) / 5 = m / 5 + 1 := by omega
        rcases hcase with hcase | hcase
        · have hstep : m + 1 + 1 + 2 * ((m + 1) / 5) =
              (m + 1 + 2 * (m / 5)) + 1 := by omega
          simp [hstep, Nat.count_succ, hPg m, ih]
        · have hm : m = 5 * (m / 5) + 4 := by omega
          have hj1 : A047369.P5825430107516875522.f1 (2 * (m / 5) + 1) =
              (m + 1 + 2 * (m / 5)) + 1 := by
            rw [(hf_pair (m / 5)).2]
            omega
          have hj2 : A047369.P5825430107516875522.f1 (2 * ((m / 5) + 1)) =
              (m + 1 + 2 * (m / 5)) + 2 := by
            rw [(hf_pair ((m / 5) + 1)).1]
            omega
          have hnot1 : ¬ ∀ j : ℕ,
              A047369.P5825430107516875522.f1 j ≠ (m + 1 + 2 * (m / 5)) + 1 := by
            intro hall
            exact hall _ hj1
          have hnot2 : ¬ ∀ j : ℕ,
              A047369.P5825430107516875522.f1 j ≠ (m + 1 + 2 * (m / 5)) + 2 := by
            intro hall
            exact hall _ hj2
          have hstep : m + 1 + 1 + 2 * ((m + 1) / 5) =
              (m + 1 + 2 * (m / 5)) + 3 := by omega
          have e3 : (m + 1 + 2 * (m / 5)) + 3 =
              ((m + 1 + 2 * (m / 5)) + 2) + 1 := by omega
          have e2 : (m + 1 + 2 * (m / 5)) + 2 =
              ((m + 1 + 2 * (m / 5)) + 1) + 1 := by omega
          simp [hstep, e3, e2, Nat.count_succ, hnot1, hnot2, hPg m, ih]
  have hnth : A047369.P5825430107516875522.a n = n + 1 + 2 * (n / 5) := by
    have h2 : Nat.nth (fun x => ∀ j, A047369.P5825430107516875522.f1 j ≠ x)
        (Nat.count (fun x => ∀ j, A047369.P5825430107516875522.f1 j ≠ x)
          (n + 1 + 2 * (n / 5))) = n + 1 + 2 * (n / 5) :=
      Nat.nth_count (hPg n)
    rw [hcount n] at h2
    have h1 : A047369.P5825430107516875522.a n =
        Nat.nth (fun x => ∀ j, A047369.P5825430107516875522.f1 j ≠ x) n := by
      simp [A047369.P5825430107516875522.a, SequenceMachineLib.nth_eq]
    rw [h1]
    exact h2
  have hfloor : ⌊((n : ℚ) / 5)⌋ = (((n / 5 : ℕ)) : ℤ) := by
    rw [Int.floor_eq_iff]
    have h1q : (((n / 5 : ℕ) : ℚ)) * 5 ≤ (n : ℚ) := by
      have h : (n / 5) * 5 ≤ n := Nat.div_mul_le_self _ _
      exact_mod_cast h
    have h2q : (n : ℚ) < ((((n / 5 : ℕ) : ℚ)) + 1) * 5 := by
      have h : n < ((n / 5) + 1) * 5 := by omega
      exact_mod_cast h
    simp only [Int.cast_natCast]
    constructor <;> linarith
  have hrhs : A047369 (n + 1) = ((n + 1 + 2 * (n / 5) : ℕ) : ℤ) := by
    simp [A047369, A047369.P276909241574497612.a, hfloor]
  rw [hrhs, hnth]
