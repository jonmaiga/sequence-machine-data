import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `fp[xor(1, 4*n)/5]` -/
theorem A047203.P4386186220184540617.correct : A047203.P4386186220184540617.Spec := by
  show ∀ n, (P4386186220184540617.a n : ℤ) = A047203 (n + 1)
  intro n
  have heven : ∀ k : ℕ, (1 ^^^ (2 * k)) = 2 * k + 1 := by
    intro k
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero => simp
    | succ i =>
      have h1 : (2 * k) / 2 = k := by omega
      have h2 : (2 * k + 1) / 2 = k := by omega
      rw [Nat.testBit_xor]
      simp [Nat.testBit_succ, h1, h2]
  have hx : ∀ j : ℕ, Nat.xor 1 (4 * j) = 4 * j + 1 := by
    intro j
    have h := heven (2 * j)
    rw [show 4 * j = 2 * (2 * j) by ring]
    exact h
  have hp_iff : ∀ j : ℕ, ((n : ℚ) < (Nat.xor 1 (4 * j) : ℚ) / 5) ↔ 5 * n ≤ 4 * j := by
    intro j
    rw [hx j]
    have e1 : (((4 * j + 1 : ℕ) : ℚ)) = 4 * (j : ℚ) + 1 := by
      push_cast
      ring
    rw [e1]
    constructor
    · intro h
      have h2 : (5 : ℚ) * (n : ℚ) < 4 * (j : ℚ) + 1 := by linarith
      have h3 : (((5 * n : ℕ) : ℚ)) < (((4 * j + 1 : ℕ) : ℚ)) := by
        push_cast
        exact h2
      have h4 : 5 * n < 4 * j + 1 := by exact_mod_cast h3
      omega
    · intro h
      have h4 : 5 * n < 4 * j + 1 := by omega
      have h3 : (((5 * n : ℕ) : ℚ)) < (((4 * j + 1 : ℕ) : ℚ)) := by exact_mod_cast h4
      push_cast at h3
      linarith
  have h_before : ∀ j : ℕ, j < (5 * n + 3) / 4 → ¬ ((n : ℚ) < (Nat.xor 1 (4 * j) : ℚ) / 5) := by
    intro j hj hp
    have hle := (hp_iff j).mp hp
    omega
  have hpow : (n : ℚ) < (Nat.xor 1 (4 * ((5 * n + 3) / 4)) : ℚ) / 5 :=
    (hp_iff _).mpr (by omega)
  have hcount : Nat.count (fun j : ℕ => (n : ℚ) < (Nat.xor 1 (4 * j) : ℚ) / 5) ((5 * n + 3) / 4) = 0 := by
    rw [Nat.count_eq_card_filter_range]
    have hf : Finset.filter (fun j : ℕ => (n : ℚ) < (Nat.xor 1 (4 * j) : ℚ) / 5)
        (Finset.range ((5 * n + 3) / 4)) = ∅ := by
      ext j
      constructor
      · intro hj
        rw [Finset.mem_filter, Finset.mem_range] at hj
        exact absurd hj.2 (h_before j hj.1)
      · intro hj
        simp at hj
    rw [hf]
    simp
  have hnth : Nat.nth (fun j : ℕ => (n : ℚ) < (Nat.xor 1 (4 * j) : ℚ) / 5) 0 = (5 * n + 3) / 4 := by
    have h := Nat.nth_count (p := fun j : ℕ => (n : ℚ) < (Nat.xor 1 (4 * j) : ℚ) / 5) hpow
    rw [hcount] at h
    exact h
  have ha_eq : P4386186220184540617.a n = (5 * n + 3) / 4 := by
    show SequenceMachineLib.nth (fun j => (n : ℚ) < P4386186220184540617.f1 j) 0 = (5 * n + 3) / 4
    rw [SequenceMachineLib.nth_eq]
    show Nat.nth (fun j : ℕ => (n : ℚ) < (Nat.xor 1 (4 * j) : ℚ) / 5) 0 = (5 * n + 3) / 4
    exact hnth
  have hB : ∀ k : ℕ, (((5 * k + 3) / 4 : ℕ) : ℤ) = P9378854928714187791.a k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 5
      · interval_cases k
        · have h := SequenceMachineLib.rec_of_lt ([0, 2, 3, 4, 5] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (show 0 < ([0, 2, 3, 4, 5] : List ℤ).length by simp)
          unfold P9378854928714187791.a
          rw [h]
          norm_num
        · have h := SequenceMachineLib.rec_of_lt ([0, 2, 3, 4, 5] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (show 1 < ([0, 2, 3, 4, 5] : List ℤ).length by simp)
          unfold P9378854928714187791.a
          rw [h]
          norm_num
        · have h := SequenceMachineLib.rec_of_lt ([0, 2, 3, 4, 5] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (show 2 < ([0, 2, 3, 4, 5] : List ℤ).length by simp)
          unfold P9378854928714187791.a
          rw [h]
          norm_num
        · have h := SequenceMachineLib.rec_of_lt ([0, 2, 3, 4, 5] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (show 3 < ([0, 2, 3, 4, 5] : List ℤ).length by simp)
          unfold P9378854928714187791.a
          rw [h]
          norm_num
        · have h := SequenceMachineLib.rec_of_lt ([0, 2, 3, 4, 5] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (show 4 < ([0, 2, 3, 4, 5] : List ℤ).length by simp)
          unfold P9378854928714187791.a
          rw [h]
          norm_num
      · have hrec : P9378854928714187791.a k = P9378854928714187791.a (k - 1) + P9378854928714187791.a (k - 4) - P9378854928714187791.a (k - 5) := by
          have h := SequenceMachineLib.rec_of_le ([0, 2, 3, 4, 5] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (Nat.le_of_not_lt hk)
          show SequenceMachineLib.rec ([0, 2, 3, 4, 5] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) k =
            SequenceMachineLib.rec ([0, 2, 3, 4, 5] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (k - 1) +
            SequenceMachineLib.rec ([0, 2, 3, 4, 5] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (k - 4) -
            SequenceMachineLib.rec ([0, 2, 3, 4, 5] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (k - 5)
          rw [h]
          simp [show k - 1 < k by omega, show k - 4 < k by omega, show k - 5 < k by omega]
        rw [hrec, ← ih (k - 1) (by omega), ← ih (k - 4) (by omega), ← ih (k - 5) (by omega)]
        have hnat : (5 * k + 3) / 4 + (5 * (k - 5) + 3) / 4 = (5 * (k - 1) + 3) / 4 + (5 * (k - 4) + 3) / 4 := by
          obtain ⟨m, rfl⟩ : ∃ m, k = m + 5 := ⟨k - 5, by omega⟩
          obtain ⟨t, r, hr, rfl⟩ : ∃ t r, r < 4 ∧ m = 4 * t + r :=
            ⟨m / 4, m % 4, Nat.mod_lt _ (by norm_num), by omega⟩
          interval_cases r <;> omega
        have hcast : (((5 * k + 3) / 4 : ℕ) : ℤ) + (((5 * (k - 5) + 3) / 4 : ℕ) : ℤ) =
            (((5 * (k - 1) + 3) / 4 : ℕ) : ℤ) + (((5 * (k - 4) + 3) / 4 : ℕ) : ℤ) := by exact_mod_cast hnat
        linarith
  rw [ha_eq]
  exact hB n
