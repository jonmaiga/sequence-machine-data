import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `record[n+1-(2*n)%5]` -/
theorem A047219.P7865520114612752211.correct : A047219.P7865520114612752211.Spec := by
  intro n
  have hf0 : ∀ k : ℕ, P7865520114612752211.f1 (5 * k) = 5 * (k : ℤ) + 1 := by
    intro k
    have hmod : 2 * (5 * k) % 5 = 0 := by omega
    simp only [P7865520114612752211.f1, SequenceMachineLib.memo_apply, hmod]
    push_cast
    ring
  have hf1 : ∀ k : ℕ, P7865520114612752211.f1 (5 * k + 1) = 5 * (k : ℤ) := by
    intro k
    have hmod : 2 * (5 * k + 1) % 5 = 2 := by omega
    simp only [P7865520114612752211.f1, SequenceMachineLib.memo_apply, hmod]
    push_cast
    ring
  have hf2 : ∀ k : ℕ, P7865520114612752211.f1 (5 * k + 2) = 5 * (k : ℤ) - 1 := by
    intro k
    have hmod : 2 * (5 * k + 2) % 5 = 4 := by omega
    simp only [P7865520114612752211.f1, SequenceMachineLib.memo_apply, hmod]
    push_cast
    ring
  have hf3 : ∀ k : ℕ, P7865520114612752211.f1 (5 * k + 3) = 5 * (k : ℤ) + 3 := by
    intro k
    have hmod : 2 * (5 * k + 3) % 5 = 1 := by omega
    simp only [P7865520114612752211.f1, SequenceMachineLib.memo_apply, hmod]
    push_cast
    ring
  have hf4 : ∀ k : ℕ, P7865520114612752211.f1 (5 * k + 4) = 5 * (k : ℤ) + 2 := by
    intro k
    have hmod : 2 * (5 * k + 4) % 5 = 3 := by omega
    simp only [P7865520114612752211.f1, SequenceMachineLib.memo_apply, hmod]
    push_cast
    ring
  have hbound : ∀ l : ℕ, P7865520114612752211.f1 l ≤ (l : ℤ) + 1 := by
    intro l
    have hnn : (0 : ℤ) ≤ ((2 * l % 5 : ℕ) : ℤ) := by
      exact_mod_cast Nat.zero_le _
    simp only [P7865520114612752211.f1, SequenceMachineLib.memo_apply]
    linarith
  have hrec0 : ∀ k l : ℕ, l < 5 * k → P7865520114612752211.f1 l < P7865520114612752211.f1 (5 * k) := by
    intro k l hl
    rw [hf0 k]
    have hb := hbound l
    have hlz : (l : ℤ) < 5 * (k : ℤ) := by exact_mod_cast hl
    linarith
  have hrec3 : ∀ k l : ℕ, l < 5 * k + 3 → P7865520114612752211.f1 l < P7865520114612752211.f1 (5 * k + 3) := by
    intro k l hl
    rw [hf3 k]
    by_cases hcase : l = 5 * k + 2
    · subst hcase
      rw [hf2 k]
      linarith
    · have hl2 : l ≤ 5 * k + 1 := by omega
      have hb := hbound l
      have hlz : (l : ℤ) ≤ 5 * (k : ℤ) + 1 := by exact_mod_cast hl2
      linarith
  have hn1 : ∀ k : ℕ, ¬ ∀ l < 5 * k + 1, P7865520114612752211.f1 l < P7865520114612752211.f1 (5 * k + 1) := by
    intro k hall
    have hlt := hall (5 * k) (by omega)
    rw [hf0 k, hf1 k] at hlt
    linarith
  have hn2 : ∀ k : ℕ, ¬ ∀ l < 5 * k + 2, P7865520114612752211.f1 l < P7865520114612752211.f1 (5 * k + 2) := by
    intro k hall
    have hlt := hall (5 * k) (by omega)
    rw [hf0 k, hf2 k] at hlt
    linarith
  have hn4 : ∀ k : ℕ, ¬ ∀ l < 5 * k + 4, P7865520114612752211.f1 l < P7865520114612752211.f1 (5 * k + 4) := by
    intro k hall
    have hlt := hall (5 * k + 3) (by omega)
    rw [hf3 k, hf4 k] at hlt
    linarith
  have hP : ∀ j : ℕ, (∀ l < j, P7865520114612752211.f1 l < P7865520114612752211.f1 j) ↔ (j % 5 = 0 ∨ j % 5 = 3) := by
    intro j
    obtain ⟨q, r, hr, hj⟩ : ∃ q r, r < 5 ∧ j = 5 * q + r :=
      ⟨j / 5, j % 5, Nat.mod_lt j (by norm_num), by omega⟩
    subst hj
    interval_cases r
    · constructor
      · intro _
        left
        omega
      · intro _ l hl
        have h := hrec0 q l (by omega)
        simpa using h
    · constructor
      · intro hall
        exact absurd hall (hn1 q)
      · intro hor
        exfalso
        rcases hor with h | h <;> omega
    · constructor
      · intro hall
        exact absurd hall (hn2 q)
      · intro hor
        exfalso
        rcases hor with h | h <;> omega
    · constructor
      · intro _
        right
        omega
      · intro _ l hl
        exact hrec3 q l hl
    · constructor
      · intro hall
        exact absurd hall (hn4 q)
      · intro hor
        exfalso
        rcases hor with h | h <;> omega
  have hcount_true : ∀ {m : ℕ}, (m % 5 = 0 ∨ m % 5 = 3) →
      Nat.count (fun j => j % 5 = 0 ∨ j % 5 = 3) (m + 1) =
        Nat.count (fun j => j % 5 = 0 ∨ j % 5 = 3) m + 1 := by
    intro m hm
    rw [Nat.count_succ]
    simp [hm]
  have hcount_false : ∀ {m : ℕ}, ¬ (m % 5 = 0 ∨ m % 5 = 3) →
      Nat.count (fun j => j % 5 = 0 ∨ j % 5 = 3) (m + 1) =
        Nat.count (fun j => j % 5 = 0 ∨ j % 5 = 3) m := by
    intro m hm
    rw [Nat.count_succ]
    simp [hm]
  have hcount_pair : ∀ k : ℕ,
      Nat.count (fun j => j % 5 = 0 ∨ j % 5 = 3) (5 * k) = 2 * k ∧
        Nat.count (fun j => j % 5 = 0 ∨ j % 5 = 3) (5 * k + 3) = 2 * k + 1 := by
    intro k
    induction k with
    | zero =>
      refine ⟨by simp, by decide⟩
    | succ k ih =>
      obtain ⟨ih0, ih3⟩ := ih
      have hQ3 : (5 * k + 3) % 5 = 0 ∨ (5 * k + 3) % 5 = 3 := Or.inr (by omega)
      have hQ4 : ¬ ((5 * k + 4) % 5 = 0 ∨ (5 * k + 4) % 5 = 3) := by
        intro h
        rcases h with h | h <;> omega
      have hQ5 : (5 * k + 5) % 5 = 0 ∨ (5 * k + 5) % 5 = 3 := Or.inl (by omega)
      have hQ6 : ¬ ((5 * k + 6) % 5 = 0 ∨ (5 * k + 6) % 5 = 3) := by
        intro h
        rcases h with h | h <;> omega
      have hQ7 : ¬ ((5 * k + 7) % 5 = 0 ∨ (5 * k + 7) % 5 = 3) := by
        intro h
        rcases h with h | h <;> omega
      have hc4 : Nat.count (fun j => j % 5 = 0 ∨ j % 5 = 3) (5 * k + 4) = 2 * k + 2 := by
        have hstep := hcount_true (m := 5 * k + 3) hQ3
        rw [show (5 * k + 3) + 1 = 5 * k + 4 by ring] at hstep
        omega
      have hc5 : Nat.count (fun j => j % 5 = 0 ∨ j % 5 = 3) (5 * k + 5) = 2 * k + 2 := by
        have hstep := hcount_false (m := 5 * k + 4) hQ4
        rw [show (5 * k + 4) + 1 = 5 * k + 5 by ring] at hstep
        omega
      have hc6 : Nat.count (fun j => j % 5 = 0 ∨ j % 5 = 3) (5 * k + 6) = 2 * k + 3 := by
        have hstep := hcount_true (m := 5 * k + 5) hQ5
        rw [show (5 * k + 5) + 1 = 5 * k + 6 by ring] at hstep
        omega
      have hc7 : Nat.count (fun j => j % 5 = 0 ∨ j % 5 = 3) (5 * k + 7) = 2 * k + 3 := by
        have hstep := hcount_false (m := 5 * k + 6) hQ6
        rw [show (5 * k + 6) + 1 = 5 * k + 7 by ring] at hstep
        omega
      have hc8 : Nat.count (fun j => j % 5 = 0 ∨ j % 5 = 3) (5 * k + 8) = 2 * k + 3 := by
        have hstep := hcount_false (m := 5 * k + 7) hQ7
        rw [show (5 * k + 7) + 1 = 5 * k + 8 by ring] at hstep
        omega
      refine ⟨?_, ?_⟩
      · have e : 5 * (k + 1) = 5 * k + 5 := by ring
        rw [e]
        omega
      · have e : 5 * (k + 1) + 3 = 5 * k + 8 := by ring
        rw [e]
        omega
  have hnth_even : ∀ k : ℕ, Nat.nth (fun j => j % 5 = 0 ∨ j % 5 = 3) (2 * k) = 5 * k := by
    intro k
    have hQ : (5 * k) % 5 = 0 ∨ (5 * k) % 5 = 3 := Or.inl (by omega)
    have h : Nat.nth (fun j => j % 5 = 0 ∨ j % 5 = 3)
        (Nat.count (fun j => j % 5 = 0 ∨ j % 5 = 3) (5 * k)) = 5 * k :=
      Nat.nth_count hQ
    rw [(hcount_pair k).1] at h
    exact h
  have hnth_odd : ∀ k : ℕ, Nat.nth (fun j => j % 5 = 0 ∨ j % 5 = 3) (2 * k + 1) = 5 * k + 3 := by
    intro k
    have hQ : (5 * k + 3) % 5 = 0 ∨ (5 * k + 3) % 5 = 3 := Or.inr (by omega)
    have h : Nat.nth (fun j => j % 5 = 0 ∨ j % 5 = 3)
        (Nat.count (fun j => j % 5 = 0 ∨ j % 5 = 3) (5 * k + 3)) = 5 * k + 3 :=
      Nat.nth_count hQ
    rw [(hcount_pair k).2] at h
    exact h
  have href_all : ∀ m : ℕ, 2 ≤ m →
      A047219.P1237294872039489274.a m = A047219.P1237294872039489274.a (m - 2) + 5 := by
    intro m hm
    have hlen : ([1, 3] : List ℕ).length ≤ m := by simpa using hm
    have h := SequenceMachineLib.rec_of_le ([1, 3] : List ℕ) (fun n a => a (n - 2) + 5) hlen
    have hlt : m - 2 < m := by omega
    simpa [A047219.P1237294872039489274.a, hlt] using h
  have hT_pair : ∀ k : ℕ,
      A047219.P1237294872039489274.a (2 * k) = 5 * k + 1 ∧
        A047219.P1237294872039489274.a (2 * k + 1) = 5 * k + 3 := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, ?_⟩
      · have h0 := SequenceMachineLib.rec_of_lt ([1, 3] : List ℕ) (fun n a => a (n - 2) + 5) (n := 0) (by decide)
        simpa [A047219.P1237294872039489274.a] using h0
      · have h1 := SequenceMachineLib.rec_of_lt ([1, 3] : List ℕ) (fun n a => a (n - 2) + 5) (n := 1) (by decide)
        simpa [A047219.P1237294872039489274.a] using h1
    | succ k ih =>
      obtain ⟨ih0, ih1⟩ := ih
      refine ⟨?_, ?_⟩
      · have earg : 2 * (k + 1) = 2 * k + 2 := by ring
        rw [earg]
        have hrec := href_all (2 * k + 2) (by omega)
        rw [show 2 * k + 2 - 2 = 2 * k by omega] at hrec
        rw [hrec, ih0]
        ring
      · have earg : 2 * (k + 1) + 1 = 2 * k + 3 := by ring
        rw [earg]
        have hrec := href_all (2 * k + 3) (by omega)
        rw [show 2 * k + 3 - 2 = 2 * k + 1 by omega] at hrec
        rw [hrec, ih1]
        ring
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hn : n = 2 * k := by omega
    subst hn
    have hnthrec : Nat.nth (fun j => ∀ l < j, P7865520114612752211.f1 l < P7865520114612752211.f1 j) (2 * k) = 5 * k := by
      simp only [hP]
      exact hnth_even k
    simp only [P7865520114612752211.a, SequenceMachineLib.memo_apply, A047219]
    rw [SequenceMachineLib.nth_eq, hnthrec, hf0 k]
    rw [show 2 * k + 1 - 1 = 2 * k by omega, (hT_pair k).1]
    push_cast
    ring
  · subst hk
    have hnthrec : Nat.nth (fun j => ∀ l < j, P7865520114612752211.f1 l < P7865520114612752211.f1 j) (2 * k + 1) = 5 * k + 3 := by
      simp only [hP]
      exact hnth_odd k
    simp only [P7865520114612752211.a, SequenceMachineLib.memo_apply, A047219]
    rw [SequenceMachineLib.nth_eq, hnthrec, hf3 k]
    rw [show 2 * k + 1 + 1 - 1 = 2 * k + 1 by omega, (hT_pair k).2]
    push_cast
    ring
