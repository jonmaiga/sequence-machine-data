import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `fp[(and(1, n)+n)/3]` -/
theorem A047241.P9931855688371379127.correct : A047241.P9931855688371379127.Spec := by
  unfold P9931855688371379127.Spec
  intro n
  have hland1 : ∀ x : ℕ, Nat.land 1 x = x % 2 := by
    intro x
    simp [Nat.land_comm]
  have hf : ∀ j : ℕ, P9931855688371379127.f1 j = ((j + j % 2 : ℕ) : ℚ) / 3 := by
    intro j
    simp only [P9931855688371379127.f1, SequenceMachineLib.memo_apply]
    rw [hland1 j]
    push_cast
    ring
  have hp_iff : ∀ j : ℕ, ((n : ℚ) < P9931855688371379127.f1 j) ↔ 3 * n < j + j % 2 := by
    intro j
    rw [hf j]
    constructor
    · intro h
      have h2 : ((3 * n : ℕ) : ℚ) < ((j + j % 2 : ℕ) : ℚ) := by
        push_cast
        push_cast at h
        linarith
      exact_mod_cast h2
    · intro h
      have h2 : ((3 * n : ℕ) : ℚ) < ((j + j % 2 : ℕ) : ℚ) := by
        exact_mod_cast h
      push_cast at h2
      push_cast
      linarith
  have hnth_of : ∀ J : ℕ, ((n : ℚ) < P9931855688371379127.f1 J) →
      (∀ j : ℕ, j < J → ¬ ((n : ℚ) < P9931855688371379127.f1 j)) →
      P9931855688371379127.a n = J := by
    intro J hJ hnot
    have hcount : Nat.count (fun j => (n : ℚ) < P9931855688371379127.f1 j) J = 0 := by
      rw [Nat.count_eq_card_filter_range, Finset.card_eq_zero,
        Finset.filter_eq_empty_iff]
      intro m hm
      rw [Finset.mem_range] at hm
      exact hnot m hm
    have hnth : Nat.nth (fun j => (n : ℚ) < P9931855688371379127.f1 j) 0 = J := by
      have h := Nat.nth_count (p := fun j => (n : ℚ) < P9931855688371379127.f1 j) hJ
      rw [hcount] at h
      exact h
    simp only [P9931855688371379127.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
    exact hnth
  have hB0 : A047241.P5476610723129142598.a 0 = 1 := by
    have hrec := SequenceMachineLib.rec_of_lt (α := ℤ) [1]
      (fun n a => (6 * (n + 1) : ℤ) - a (n - 1) - 8) (n := 0) (by simp)
    simpa [A047241.P5476610723129142598.a] using hrec
  have hBstep : ∀ n : ℕ, 1 ≤ n → A047241.P5476610723129142598.a n =
      (6 * ((n : ℤ) + 1)) - A047241.P5476610723129142598.a (n - 1) - 8 := by
    intro n hn
    have hrec := SequenceMachineLib.rec_of_le (α := ℤ) [1]
      (fun n a => (6 * (n + 1) : ℤ) - a (n - 1) - 8) (n := n) (by simpa using hn)
    have hlt : n - 1 < n := by omega
    simp only [A047241.P5476610723129142598.a]
    rw [hrec]
    simp [hlt]
  have hB1 : A047241.P5476610723129142598.a 1 = 3 := by
    rw [hBstep 1 (by omega)]
    simp [hB0]
  have hB2 : ∀ n : ℕ, A047241.P5476610723129142598.a (n + 2) =
      A047241.P5476610723129142598.a n + 6 := by
    intro n
    have e1 : A047241.P5476610723129142598.a (n + 2) =
        (6 * (((n + 2 : ℕ) : ℤ) + 1)) - A047241.P5476610723129142598.a (n + 1) - 8 :=
      hBstep (n + 2) (by omega)
    have e2 : A047241.P5476610723129142598.a (n + 1) =
        (6 * (((n + 1 : ℕ) : ℤ) + 1)) - A047241.P5476610723129142598.a n - 8 :=
      hBstep (n + 1) (by omega)
    rw [e1, e2]
    push_cast
    ring
  have hBform : ∀ n : ℕ, A047241.P5476610723129142598.a n =
      if n % 2 = 0 then 3 * (n : ℤ) + 1 else 3 * (n : ℤ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn0 : n = 0
      · subst hn0
        simp [hB0]
      by_cases hn1 : n = 1
      · subst hn1
        norm_num [hB1]
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      have ihm := ih m (by omega)
      rw [hB2 m, ihm]
      have hpar : (m + 2) % 2 = m % 2 := by omega
      rw [hpar]
      by_cases hm : m % 2 = 0 <;> simp [hm] <;> push_cast <;> ring
  have hRHS : A047241 (n + 1) = A047241.P5476610723129142598.a n := by
    simp [A047241]
  by_cases hn : n % 2 = 0
  · have ha : P9931855688371379127.a n = 3 * n + 1 := by
      apply hnth_of
      · rw [hp_iff]
        omega
      · intro j hj hjp
        have hsum := (hp_iff j).mp hjp
        omega
    rw [hRHS, ha, hBform n, if_pos hn]
    push_cast <;> ring
  · have ha : P9931855688371379127.a n = 3 * n := by
      apply hnth_of
      · rw [hp_iff]
        omega
      · intro j hj hjp
        have hsum := (hp_iff j).mp hjp
        omega
    rw [hRHS, ha, hBform n, if_neg hn]
    push_cast <;> ring
