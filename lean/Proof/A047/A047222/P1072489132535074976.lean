import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `record[(n+3)%5+n-3]` -/
theorem A047222.P1072489132535074976.correct : A047222.P1072489132535074976.Spec := by
  have hf0 : ∀ k : ℕ, P1072489132535074976.f1 (5 * k) = 5 * (k : ℤ) := by
    intro k
    have hm : (5 * k + 3) % 5 = 3 := by omega
    simp only [P1072489132535074976.f1, SequenceMachineLib.memo_apply, hm]
    push_cast
    ring
  have hf1 : ∀ k : ℕ, P1072489132535074976.f1 (5 * k + 1) = 5 * (k : ℤ) + 2 := by
    intro k
    have hm : (5 * k + 1 + 3) % 5 = 4 := by omega
    simp only [P1072489132535074976.f1, SequenceMachineLib.memo_apply, hm]
    push_cast
    ring
  have hf2 : ∀ k : ℕ, P1072489132535074976.f1 (5 * k + 2) = 5 * (k : ℤ) - 1 := by
    intro k
    have hm : (5 * k + 2 + 3) % 5 = 0 := by omega
    simp only [P1072489132535074976.f1, SequenceMachineLib.memo_apply, hm]
    push_cast
    ring
  have hf3 : ∀ k : ℕ, P1072489132535074976.f1 (5 * k + 3) = 5 * (k : ℤ) + 1 := by
    intro k
    have hm : (5 * k + 3 + 3) % 5 = 1 := by omega
    simp only [P1072489132535074976.f1, SequenceMachineLib.memo_apply, hm]
    push_cast
    ring
  have hf4 : ∀ k : ℕ, P1072489132535074976.f1 (5 * k + 4) = 5 * (k : ℤ) + 3 := by
    intro k
    have hm : (5 * k + 4 + 3) % 5 = 2 := by omega
    simp only [P1072489132535074976.f1, SequenceMachineLib.memo_apply, hm]
    push_cast
    ring
  have hP : ∀ j : ℕ, (∀ l < j, P1072489132535074976.f1 l < P1072489132535074976.f1 j) ↔
      j % 5 = 0 ∨ j % 5 = 1 ∨ j % 5 = 4 := by
    intro j
    obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 5 ∧ j = 5 * k + r :=
      ⟨j / 5, j % 5, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod j 5).symm⟩
    have hmodj : (5 * k + r) % 5 = r := by omega
    interval_cases r
    · constructor
      · intro _
        exact Or.inl hmodj
      · intro _
        intro l hl
        obtain ⟨t, s, hs, rfl⟩ : ∃ t s, s < 5 ∧ l = 5 * t + s :=
          ⟨l / 5, l % 5, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod l 5).symm⟩
        interval_cases s <;> simp only [hf0, hf1, hf2, hf3, hf4, add_zero] <;> omega
    · constructor
      · intro _
        exact Or.inr (Or.inl hmodj)
      · intro _
        intro l hl
        obtain ⟨t, s, hs, rfl⟩ : ∃ t s, s < 5 ∧ l = 5 * t + s :=
          ⟨l / 5, l % 5, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod l 5).symm⟩
        interval_cases s <;> simp only [hf0, hf1, hf2, hf3, hf4, add_zero] <;> omega
    · constructor
      · intro hrec
        exfalso
        have hlt := hrec (5 * k + 1) (by omega)
        simp only [hf1, hf2] at hlt
        omega
      · intro h
        exfalso
        rw [hmodj] at h
        rcases h with h | h | h <;> omega
    · constructor
      · intro hrec
        exfalso
        have hlt := hrec (5 * k + 1) (by omega)
        simp only [hf1, hf3] at hlt
        omega
      · intro h
        exfalso
        rw [hmodj] at h
        rcases h with h | h | h <;> omega
    · constructor
      · intro _
        exact Or.inr (Or.inr hmodj)
      · intro _
        intro l hl
        obtain ⟨t, s, hs, rfl⟩ : ∃ t s, s < 5 ∧ l = 5 * t + s :=
          ⟨l / 5, l % 5, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod l 5).symm⟩
        interval_cases s <;> simp only [hf0, hf1, hf2, hf3, hf4, add_zero] <;> omega
  have hcount5 : ∀ m : ℕ, Nat.count (fun j => j % 5 = 0 ∨ j % 5 = 1 ∨ j % 5 = 4) (5 * m) = 3 * m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have q0 : (5 * m) % 5 = 0 ∨ (5 * m) % 5 = 1 ∨ (5 * m) % 5 = 4 :=
        Or.inl (by omega)
      have q1 : (5 * m + 1) % 5 = 0 ∨ (5 * m + 1) % 5 = 1 ∨ (5 * m + 1) % 5 = 4 :=
        Or.inr (Or.inl (by omega))
      have q2 : ¬ ((5 * m + 1 + 1) % 5 = 0 ∨ (5 * m + 1 + 1) % 5 = 1 ∨
          (5 * m + 1 + 1) % 5 = 4) := by
        intro h
        rcases h with h | h | h <;> omega
      have q3 : ¬ ((5 * m + 1 + 1 + 1) % 5 = 0 ∨ (5 * m + 1 + 1 + 1) % 5 = 1 ∨
          (5 * m + 1 + 1 + 1) % 5 = 4) := by
        intro h
        rcases h with h | h | h <;> omega
      have q4 : (5 * m + 1 + 1 + 1 + 1) % 5 = 0 ∨
          (5 * m + 1 + 1 + 1 + 1) % 5 = 1 ∨
          (5 * m + 1 + 1 + 1 + 1) % 5 = 4 :=
        Or.inr (Or.inr (by omega))
      have h5 : 5 * (m + 1) = 5 * m + 1 + 1 + 1 + 1 + 1 := by ring
      rw [h5]
      simp only [Nat.count_succ, ih, q0, q1, q2, q3, q4, if_true, if_false] <;> omega
  have hcount1 : ∀ m : ℕ, Nat.count (fun j => j % 5 = 0 ∨ j % 5 = 1 ∨ j % 5 = 4) (5 * m + 1) = 3 * m + 1 := by
    intro m
    have q0 : (5 * m) % 5 = 0 ∨ (5 * m) % 5 = 1 ∨ (5 * m) % 5 = 4 :=
      Or.inl (by omega)
    rw [show 5 * m + 1 = (5 * m) + 1 by ring]
    simp only [Nat.count_succ, hcount5 m, q0, if_true]
  have hcount4 : ∀ m : ℕ, Nat.count (fun j => j % 5 = 0 ∨ j % 5 = 1 ∨ j % 5 = 4) (5 * m + 4) = 3 * m + 2 := by
    intro m
    have q0 : (5 * m) % 5 = 0 ∨ (5 * m) % 5 = 1 ∨ (5 * m) % 5 = 4 :=
      Or.inl (by omega)
    have q1 : (5 * m + 1) % 5 = 0 ∨ (5 * m + 1) % 5 = 1 ∨ (5 * m + 1) % 5 = 4 :=
      Or.inr (Or.inl (by omega))
    have q2 : ¬ ((5 * m + 1 + 1) % 5 = 0 ∨ (5 * m + 1 + 1) % 5 = 1 ∨
        (5 * m + 1 + 1) % 5 = 4) := by
      intro h
      rcases h with h | h | h <;> omega
    have q3 : ¬ ((5 * m + 1 + 1 + 1) % 5 = 0 ∨ (5 * m + 1 + 1 + 1) % 5 = 1 ∨
        (5 * m + 1 + 1 + 1) % 5 = 4) := by
      intro h
      rcases h with h | h | h <;> omega
    rw [show 5 * m + 4 = 5 * m + 1 + 1 + 1 + 1 by ring]
    simp only [Nat.count_succ, hcount5 m, q0, q1, q2, q3, if_true, if_false] <;> omega
  have ha0 : ∀ q : ℕ, P1072489132535074976.a (3 * q) = 5 * (q : ℤ) := by
    intro q
    have hnth : Nat.nth (fun j => ∀ l < j, P1072489132535074976.f1 l < P1072489132535074976.f1 j)
        (3 * q) = 5 * q := by
      have h := Nat.nth_count (p := fun j => j % 5 = 0 ∨ j % 5 = 1 ∨ j % 5 = 4)
        (show (5 * q) % 5 = 0 ∨ (5 * q) % 5 = 1 ∨ (5 * q) % 5 = 4 from Or.inl (by omega))
      rw [hcount5 q] at h
      simp only [hP]
      exact h
    simp only [P1072489132535074976.a, SequenceMachineLib.memo_apply]
    rw [SequenceMachineLib.nth_eq, hnth, hf0 q]
  have ha1 : ∀ q : ℕ, P1072489132535074976.a (3 * q + 1) = 5 * (q : ℤ) + 2 := by
    intro q
    have hnth : Nat.nth (fun j => ∀ l < j, P1072489132535074976.f1 l < P1072489132535074976.f1 j)
        (3 * q + 1) = 5 * q + 1 := by
      have h := Nat.nth_count (p := fun j => j % 5 = 0 ∨ j % 5 = 1 ∨ j % 5 = 4)
        (show (5 * q + 1) % 5 = 0 ∨ (5 * q + 1) % 5 = 1 ∨ (5 * q + 1) % 5 = 4 from
          Or.inr (Or.inl (by omega)))
      rw [hcount1 q] at h
      simp only [hP]
      exact h
    simp only [P1072489132535074976.a, SequenceMachineLib.memo_apply]
    rw [SequenceMachineLib.nth_eq, hnth, hf1 q]
  have ha2 : ∀ q : ℕ, P1072489132535074976.a (3 * q + 2) = 5 * (q : ℤ) + 3 := by
    intro q
    have hnth : Nat.nth (fun j => ∀ l < j, P1072489132535074976.f1 l < P1072489132535074976.f1 j)
        (3 * q + 2) = 5 * q + 4 := by
      have h := Nat.nth_count (p := fun j => j % 5 = 0 ∨ j % 5 = 1 ∨ j % 5 = 4)
        (show (5 * q + 4) % 5 = 0 ∨ (5 * q + 4) % 5 = 1 ∨ (5 * q + 4) % 5 = 4 from
          Or.inr (Or.inr (by omega)))
      rw [hcount4 q] at h
      simp only [hP]
      exact h
    simp only [P1072489132535074976.a, SequenceMachineLib.memo_apply]
    rw [SequenceMachineLib.nth_eq, hnth, hf4 q]
  have hp0 : P1072489132535074976.a 0 = 0 := by simpa using ha0 0
  have hp1 : P1072489132535074976.a 1 = 2 := by simpa using ha1 0
  have hp2 : P1072489132535074976.a 2 = 3 := by simpa using ha2 0
  have hp3 : P1072489132535074976.a 3 = 5 := by simpa using ha0 1
  have hb0 : P6769316524413247814.a 0 = 0 := by
    simp [P6769316524413247814.a, SequenceMachineLib.rec_of_lt]
  have hb1 : P6769316524413247814.a 1 = 2 := by
    simp [P6769316524413247814.a, SequenceMachineLib.rec_of_lt]
  have hb2 : P6769316524413247814.a 2 = 3 := by
    simp [P6769316524413247814.a, SequenceMachineLib.rec_of_lt]
  have hb3 : P6769316524413247814.a 3 = 5 := by
    simp [P6769316524413247814.a, SequenceMachineLib.rec_of_lt]
  have key : ∀ n : ℕ, P1072489132535074976.a n = P6769316524413247814.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hnlt : n < 4
      · interval_cases n <;> simp [hp0, hp1, hp2, hp3, hb0, hb1, hb2, hb3]
      · have hn : 4 ≤ n := by omega
        have hrec : P6769316524413247814.a n =
            P6769316524413247814.a (n - 1) + P6769316524413247814.a (n - 3) -
              P6769316524413247814.a (n - 4) := by
          simp only [P6769316524413247814.a]
          rw [SequenceMachineLib.rec_of_le ([0, 2, 3, 5] : List ℤ)
            (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (by simpa using hn)]
          simp only [show n - 1 < n by omega, show n - 3 < n by omega,
            show n - 4 < n by omega, if_true]
        rw [hrec, ← ih (n - 1) (by omega), ← ih (n - 3) (by omega), ← ih (n - 4) (by omega)]
        obtain ⟨q, s, hs, rfl⟩ : ∃ q s, s < 3 ∧ n = 3 * q + s :=
          ⟨n / 3, n % 3, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 3).symm⟩
        interval_cases s
        · obtain ⟨q', rfl⟩ : ∃ q', q = q' + 2 := ⟨q - 2, by omega⟩
          have e1 : 3 * (q' + 2) + 0 - 1 = 3 * (q' + 1) + 2 := by omega
          have e3 : 3 * (q' + 2) + 0 - 3 = 3 * (q' + 1) + 0 := by omega
          have e4 : 3 * (q' + 2) + 0 - 4 = 3 * q' + 2 := by omega
          rw [e1, e3, e4]
          simp only [add_zero, ha0, ha1, ha2]
          push_cast
          ring
        · obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
          have e1 : 3 * (q' + 1) + 1 - 1 = 3 * (q' + 1) + 0 := by omega
          have e3 : 3 * (q' + 1) + 1 - 3 = 3 * q' + 1 := by omega
          have e4 : 3 * (q' + 1) + 1 - 4 = 3 * q' + 0 := by omega
          rw [e1, e3, e4]
          simp only [add_zero, ha0, ha1, ha2]
          push_cast
          ring
        · obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
          have e1 : 3 * (q' + 1) + 2 - 1 = 3 * (q' + 1) + 1 := by omega
          have e3 : 3 * (q' + 1) + 2 - 3 = 3 * q' + 2 := by omega
          have e4 : 3 * (q' + 1) + 2 - 4 = 3 * q' + 1 := by omega
          rw [e1, e3, e4]
          simp only [add_zero, ha0, ha1, ha2]
          push_cast
          ring
  intro n
  rw [key n]
  simp only [A047222, Nat.add_sub_cancel]
