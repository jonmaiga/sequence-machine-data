import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `record[n^((n%7)²%3)]` -/
theorem A047380.P8415639751147188787.correct : A047380.P8415639751147188787.Spec := by
  intro n
  have hf : ∀ m : ℕ, P8415639751147188787.f1 m = m ^ ((m % 7) ^ 2 % 3) := by
    intro m
    simp only [P8415639751147188787.f1, SequenceMachineLib.memo_apply]
  have hexp : ∀ m : ℕ, (m % 7) ^ 2 % 3 = 0 ∨ (m % 7) ^ 2 % 3 = 1 := by
    intro m
    have hm : m % 7 < 7 := Nat.mod_lt m (by decide)
    have hcases : m % 7 = 0 ∨ m % 7 = 1 ∨ m % 7 = 2 ∨ m % 7 = 3 ∨ m % 7 = 4 ∨ m % 7 = 5 ∨ m % 7 = 6 := by omega
    rcases hcases with h | h | h | h | h | h | h <;> rw [h] <;> decide
  have hP : ∀ j : ℕ, (∀ l < j, P8415639751147188787.f1 l < P8415639751147188787.f1 j) ↔ (j = 0 ∨ (2 ≤ j ∧ (j % 7) ^ 2 % 3 = 1)) := by
    intro j
    constructor
    · intro hj
      rcases hexp j with he | he
      · by_cases hj0 : j = 0
        · exact Or.inl hj0
        · exfalso
          have hpos : 0 < j := by omega
          have hlt := hj 0 hpos
          rw [hf 0, hf j, he] at hlt
          simp at hlt
      · by_cases hj0 : j = 0
        · exact Or.inl hj0
        · have hj1 : j ≠ 1 := by
            rintro rfl
            have hlt := hj 0 (by decide)
            rw [hf 0, hf 1] at hlt
            norm_num at hlt
          have hj2 : 2 ≤ j := by omega
          exact Or.inr ⟨hj2, he⟩
    · intro hj l hl
      rcases hj with rfl | ⟨hj2, he⟩
      · exact absurd hl (Nat.not_lt_zero l)
      · rw [hf l, hf j]
        rcases hexp l with hl0 | hl1
        · rw [hl0, he]
          simp only [pow_zero, pow_one]
          omega
        · rw [hl1, he]
          simp only [pow_one]
          exact hl
  have hQ0 : (0 = 0 ∨ (2 ≤ 0 ∧ ((0 : ℕ) % 7) ^ 2 % 3 = 1)) := Or.inl rfl
  have hQ2 : ∀ q : ℕ, (7 * q + 2 = 0 ∨ (2 ≤ 7 * q + 2 ∧ ((7 * q + 2) % 7) ^ 2 % 3 = 1)) := by
    intro q
    refine Or.inr ⟨by omega, ?_⟩
    have hm : (7 * q + 2) % 7 = 2 := by omega
    rw [hm]
    decide
  have hQ3 : ∀ q : ℕ, ¬ (7 * q + 3 = 0 ∨ (2 ≤ 7 * q + 3 ∧ ((7 * q + 3) % 7) ^ 2 % 3 = 1)) := by
    intro q h
    rcases h with h0 | ⟨-, he⟩
    · omega
    · have hm : (7 * q + 3) % 7 = 3 := by omega
      rw [hm] at he
      norm_num at he
  have hQ4 : ∀ q : ℕ, (7 * q + 4 = 0 ∨ (2 ≤ 7 * q + 4 ∧ ((7 * q + 4) % 7) ^ 2 % 3 = 1)) := by
    intro q
    refine Or.inr ⟨by omega, ?_⟩
    have hm : (7 * q + 4) % 7 = 4 := by omega
    rw [hm]
    decide
  have hQ5 : ∀ q : ℕ, (7 * q + 5 = 0 ∨ (2 ≤ 7 * q + 5 ∧ ((7 * q + 5) % 7) ^ 2 % 3 = 1)) := by
    intro q
    refine Or.inr ⟨by omega, ?_⟩
    have hm : (7 * q + 5) % 7 = 5 := by omega
    rw [hm]
    decide
  have hQ6 : ∀ q : ℕ, ¬ (7 * q + 6 = 0 ∨ (2 ≤ 7 * q + 6 ∧ ((7 * q + 6) % 7) ^ 2 % 3 = 1)) := by
    intro q h
    rcases h with h0 | ⟨-, he⟩
    · omega
    · have hm : (7 * q + 6) % 7 = 6 := by omega
      rw [hm] at he
      norm_num at he
  have hQ7 : ∀ q : ℕ, ¬ (7 * q + 7 = 0 ∨ (2 ≤ 7 * q + 7 ∧ ((7 * q + 7) % 7) ^ 2 % 3 = 1)) := by
    intro q h
    rcases h with h0 | ⟨-, he⟩
    · omega
    · have hm : (7 * q + 7) % 7 = 0 := by omega
      rw [hm] at he
      norm_num at he
  have hQ8 : ∀ q : ℕ, (7 * q + 8 = 0 ∨ (2 ≤ 7 * q + 8 ∧ ((7 * q + 8) % 7) ^ 2 % 3 = 1)) := by
    intro q
    refine Or.inr ⟨by omega, ?_⟩
    have hm : (7 * q + 8) % 7 = 1 := by omega
    rw [hm]
    decide
  have s2 : ∀ q : ℕ, Nat.count (fun j : ℕ => j = 0 ∨ (2 ≤ j ∧ (j % 7) ^ 2 % 3 = 1)) (7 * q + 3) = Nat.count (fun j : ℕ => j = 0 ∨ (2 ≤ j ∧ (j % 7) ^ 2 % 3 = 1)) (7 * q + 2) + if (fun j : ℕ => j = 0 ∨ (2 ≤ j ∧ (j % 7) ^ 2 % 3 = 1)) (7 * q + 2) then 1 else 0 := by
    intro q
    rw [show 7 * q + 3 = (7 * q + 2) + 1 by ring, Nat.count_succ]
  have s3 : ∀ q : ℕ, Nat.count (fun j : ℕ => j = 0 ∨ (2 ≤ j ∧ (j % 7) ^ 2 % 3 = 1)) (7 * q + 4) = Nat.count (fun j : ℕ => j = 0 ∨ (2 ≤ j ∧ (j % 7) ^ 2 % 3 = 1)) (7 * q + 3) + if (fun j : ℕ => j = 0 ∨ (2 ≤ j ∧ (j % 7) ^ 2 % 3 = 1)) (7 * q + 3) then 1 else 0 := by
    intro q
    rw [show 7 * q + 4 = (7 * q + 3) + 1 by ring, Nat.count_succ]
  have s4 : ∀ q : ℕ, Nat.count (fun j : ℕ => j = 0 ∨ (2 ≤ j ∧ (j % 7) ^ 2 % 3 = 1)) (7 * q + 5) = Nat.count (fun j : ℕ => j = 0 ∨ (2 ≤ j ∧ (j % 7) ^ 2 % 3 = 1)) (7 * q + 4) + if (fun j : ℕ => j = 0 ∨ (2 ≤ j ∧ (j % 7) ^ 2 % 3 = 1)) (7 * q + 4) then 1 else 0 := by
    intro q
    rw [show 7 * q + 5 = (7 * q + 4) + 1 by ring, Nat.count_succ]
  have s5 : ∀ q : ℕ, Nat.count (fun j : ℕ => j = 0 ∨ (2 ≤ j ∧ (j % 7) ^ 2 % 3 = 1)) (7 * q + 6) = Nat.count (fun j : ℕ => j = 0 ∨ (2 ≤ j ∧ (j % 7) ^ 2 % 3 = 1)) (7 * q + 5) + if (fun j : ℕ => j = 0 ∨ (2 ≤ j ∧ (j % 7) ^ 2 % 3 = 1)) (7 * q + 5) then 1 else 0 := by
    intro q
    rw [show 7 * q + 6 = (7 * q + 5) + 1 by ring, Nat.count_succ]
  have s6 : ∀ q : ℕ, Nat.count (fun j : ℕ => j = 0 ∨ (2 ≤ j ∧ (j % 7) ^ 2 % 3 = 1)) (7 * q + 7) = Nat.count (fun j : ℕ => j = 0 ∨ (2 ≤ j ∧ (j % 7) ^ 2 % 3 = 1)) (7 * q + 6) + if (fun j : ℕ => j = 0 ∨ (2 ≤ j ∧ (j % 7) ^ 2 % 3 = 1)) (7 * q + 6) then 1 else 0 := by
    intro q
    rw [show 7 * q + 7 = (7 * q + 6) + 1 by ring, Nat.count_succ]
  have s7 : ∀ q : ℕ, Nat.count (fun j : ℕ => j = 0 ∨ (2 ≤ j ∧ (j % 7) ^ 2 % 3 = 1)) (7 * q + 8) = Nat.count (fun j : ℕ => j = 0 ∨ (2 ≤ j ∧ (j % 7) ^ 2 % 3 = 1)) (7 * q + 7) + if (fun j : ℕ => j = 0 ∨ (2 ≤ j ∧ (j % 7) ^ 2 % 3 = 1)) (7 * q + 7) then 1 else 0 := by
    intro q
    rw [show 7 * q + 8 = (7 * q + 7) + 1 by ring, Nat.count_succ]
  have s8 : ∀ q : ℕ, Nat.count (fun j : ℕ => j = 0 ∨ (2 ≤ j ∧ (j % 7) ^ 2 % 3 = 1)) (7 * q + 9) = Nat.count (fun j : ℕ => j = 0 ∨ (2 ≤ j ∧ (j % 7) ^ 2 % 3 = 1)) (7 * q + 8) + if (fun j : ℕ => j = 0 ∨ (2 ≤ j ∧ (j % 7) ^ 2 % 3 = 1)) (7 * q + 8) then 1 else 0 := by
    intro q
    rw [show 7 * q + 9 = (7 * q + 8) + 1 by ring, Nat.count_succ]
  have hcount2 : ∀ q : ℕ, Nat.count (fun j : ℕ => j = 0 ∨ (2 ≤ j ∧ (j % 7) ^ 2 % 3 = 1)) (7 * q + 2) = 4 * q + 1 := by
    intro q
    induction q with
    | zero => decide
    | succ q ih =>
      rw [show 7 * (q + 1) + 2 = 7 * q + 9 by ring, s8 q, s7 q, s6 q, s5 q, s4 q, s3 q, s2 q, ih]
      rw [if_pos (hQ2 q), if_neg (hQ3 q), if_pos (hQ4 q), if_pos (hQ5 q), if_neg (hQ6 q), if_neg (hQ7 q), if_pos (hQ8 q)]
      omega
  have hcount4 : ∀ q : ℕ, Nat.count (fun j : ℕ => j = 0 ∨ (2 ≤ j ∧ (j % 7) ^ 2 % 3 = 1)) (7 * q + 4) = 4 * q + 2 := by
    intro q
    rw [s3 q, s2 q, hcount2 q, if_pos (hQ2 q), if_neg (hQ3 q)]
  have hcount5 : ∀ q : ℕ, Nat.count (fun j : ℕ => j = 0 ∨ (2 ≤ j ∧ (j % 7) ^ 2 % 3 = 1)) (7 * q + 5) = 4 * q + 3 := by
    intro q
    rw [s4 q, hcount4 q, if_pos (hQ4 q)]
  have hcount8 : ∀ q : ℕ, Nat.count (fun j : ℕ => j = 0 ∨ (2 ≤ j ∧ (j % 7) ^ 2 % 3 = 1)) (7 * q + 8) = 4 * q + 4 := by
    intro q
    rw [s7 q, s6 q, s5 q, hcount5 q, if_pos (hQ5 q), if_neg (hQ6 q), if_neg (hQ7 q)]
  have hnth0 : Nat.nth (fun j => ∀ l < j, P8415639751147188787.f1 l < P8415639751147188787.f1 j) 0 = 0 := by
    have h := Nat.nth_count (p := fun j : ℕ => j = 0 ∨ (2 ≤ j ∧ (j % 7) ^ 2 % 3 = 1)) hQ0
    simp only [hP]
    simpa using h
  have hnth1 : ∀ q : ℕ, Nat.nth (fun j => ∀ l < j, P8415639751147188787.f1 l < P8415639751147188787.f1 j) (4 * q + 1) = 7 * q + 2 := by
    intro q
    have h := Nat.nth_count (p := fun j : ℕ => j = 0 ∨ (2 ≤ j ∧ (j % 7) ^ 2 % 3 = 1)) (hQ2 q)
    rw [hcount2 q] at h
    simp only [hP]
    exact h
  have hnth2 : ∀ q : ℕ, Nat.nth (fun j => ∀ l < j, P8415639751147188787.f1 l < P8415639751147188787.f1 j) (4 * q + 2) = 7 * q + 4 := by
    intro q
    have h := Nat.nth_count (p := fun j : ℕ => j = 0 ∨ (2 ≤ j ∧ (j % 7) ^ 2 % 3 = 1)) (hQ4 q)
    rw [hcount4 q] at h
    simp only [hP]
    exact h
  have hnth3 : ∀ q : ℕ, Nat.nth (fun j => ∀ l < j, P8415639751147188787.f1 l < P8415639751147188787.f1 j) (4 * q + 3) = 7 * q + 5 := by
    intro q
    have h := Nat.nth_count (p := fun j : ℕ => j = 0 ∨ (2 ≤ j ∧ (j % 7) ^ 2 % 3 = 1)) (hQ5 q)
    rw [hcount5 q] at h
    simp only [hP]
    exact h
  have hnth4 : ∀ q : ℕ, Nat.nth (fun j => ∀ l < j, P8415639751147188787.f1 l < P8415639751147188787.f1 j) (4 * q + 4) = 7 * q + 8 := by
    intro q
    have h := Nat.nth_count (p := fun j : ℕ => j = 0 ∨ (2 ≤ j ∧ (j % 7) ^ 2 % 3 = 1)) (hQ8 q)
    rw [hcount8 q] at h
    simp only [hP]
    exact h
  have hf0 : P8415639751147188787.f1 0 = 1 := by
    rw [hf 0]
    decide
  have hf2 : ∀ q : ℕ, P8415639751147188787.f1 (7 * q + 2) = 7 * q + 2 := by
    intro q
    have hm : (7 * q + 2) % 7 = 2 := by omega
    rw [hf (7 * q + 2), hm]
    simp
  have hf4 : ∀ q : ℕ, P8415639751147188787.f1 (7 * q + 4) = 7 * q + 4 := by
    intro q
    have hm : (7 * q + 4) % 7 = 4 := by omega
    rw [hf (7 * q + 4), hm]
    simp
  have hf5 : ∀ q : ℕ, P8415639751147188787.f1 (7 * q + 5) = 7 * q + 5 := by
    intro q
    have hm : (7 * q + 5) % 7 = 5 := by omega
    rw [hf (7 * q + 5), hm]
    simp
  have hf8 : ∀ q : ℕ, P8415639751147188787.f1 (7 * q + 8) = 7 * q + 8 := by
    intro q
    have hm : (7 * q + 8) % 7 = 1 := by omega
    rw [hf (7 * q + 8), hm]
    simp
  have ha0 : P8415639751147188787.a 0 = 1 := by
    simp only [P8415639751147188787.a, SequenceMachineLib.memo_apply]
    rw [SequenceMachineLib.nth_eq, hnth0, hf0]
  have ha1q : ∀ q : ℕ, P8415639751147188787.a (4 * q + 1) = 7 * q + 2 := by
    intro q
    simp only [P8415639751147188787.a, SequenceMachineLib.memo_apply]
    rw [SequenceMachineLib.nth_eq, hnth1 q, hf2 q]
  have ha2q : ∀ q : ℕ, P8415639751147188787.a (4 * q + 2) = 7 * q + 4 := by
    intro q
    simp only [P8415639751147188787.a, SequenceMachineLib.memo_apply]
    rw [SequenceMachineLib.nth_eq, hnth2 q, hf4 q]
  have ha3q : ∀ q : ℕ, P8415639751147188787.a (4 * q + 3) = 7 * q + 5 := by
    intro q
    simp only [P8415639751147188787.a, SequenceMachineLib.memo_apply]
    rw [SequenceMachineLib.nth_eq, hnth3 q, hf5 q]
  have ha4q : ∀ q : ℕ, P8415639751147188787.a (4 * q + 4) = 7 * q + 8 := by
    intro q
    simp only [P8415639751147188787.a, SequenceMachineLib.memo_apply]
    rw [SequenceMachineLib.nth_eq, hnth4 q, hf8 q]
  have ha1 : P8415639751147188787.a 1 = 2 := by simpa using ha1q 0
  have ha2 : P8415639751147188787.a 2 = 4 := by simpa using ha2q 0
  have ha3 : P8415639751147188787.a 3 = 5 := by simpa using ha3q 0
  have ha4 : P8415639751147188787.a 4 = 8 := by simpa using ha4q 0
  have ha5 : P8415639751147188787.a 5 = 9 := by simpa using ha1q 1
  have hb0 : A047380.P303040601324258645.a 0 = 1 := by
    simp only [A047380.P303040601324258645.a]
    exact SequenceMachineLib.rec_of_lt _ _ (by decide)
  have hb1 : A047380.P303040601324258645.a 1 = 2 := by
    simp only [A047380.P303040601324258645.a]
    exact SequenceMachineLib.rec_of_lt _ _ (by decide)
  have hb2 : A047380.P303040601324258645.a 2 = 4 := by
    simp only [A047380.P303040601324258645.a]
    exact SequenceMachineLib.rec_of_lt _ _ (by decide)
  have hb3 : A047380.P303040601324258645.a 3 = 5 := by
    simp only [A047380.P303040601324258645.a]
    exact SequenceMachineLib.rec_of_lt _ _ (by decide)
  have hb4 : A047380.P303040601324258645.a 4 = 8 := by
    simp only [A047380.P303040601324258645.a]
    exact SequenceMachineLib.rec_of_lt _ _ (by decide)
  have hb_step : ∀ m : ℕ, 5 ≤ m → A047380.P303040601324258645.a m = A047380.P303040601324258645.a (m - 1) + A047380.P303040601324258645.a (m - 4) - A047380.P303040601324258645.a (m - 5) := by
    intro m hm
    have hlen : ([1, 2, 4, 5, 8] : List ℤ).length ≤ m := by exact hm
    simp only [A047380.P303040601324258645.a]
    rw [SequenceMachineLib.rec_of_le _ _ hlen]
    simp [show m - 1 < m by omega, show m - 4 < m by omega, show m - 5 < m by omega]
  have key : ∀ m : ℕ, (P8415639751147188787.a m : ℤ) = A047380.P303040601324258645.a m := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      by_cases hm5 : m < 5
      · interval_cases m
        · rw [ha0, hb0]; norm_num
        · rw [ha1, hb1]; norm_num
        · rw [ha2, hb2]; norm_num
        · rw [ha3, hb3]; norm_num
        · rw [ha4, hb4]; norm_num
      · have hm : 5 ≤ m := by omega
        rw [hb_step m hm, ← ih (m - 1) (by omega), ← ih (m - 4) (by omega), ← ih (m - 5) (by omega)]
        obtain ⟨q, r, hr, hmq⟩ : ∃ q r : ℕ, r < 4 ∧ m - 5 = 4 * q + r := ⟨(m - 5) / 4, (m - 5) % 4, Nat.mod_lt _ (by decide), by omega⟩
        interval_cases r
        · rcases q with _ | q'
          · have e5 : m = 5 := by omega
            have e4 : m - 1 = 4 := by omega
            have e1 : m - 4 = 1 := by omega
            have e0 : m - 5 = 0 := by omega
            rw [e4, e1, e0, e5, ha4, ha1, ha0, ha5]
            norm_num
          · have em1 : m - 1 = 4 * (q' + 1) + 4 := by omega
            have em4 : m - 4 = 4 * (q' + 1) + 1 := by omega
            have em5 : m - 5 = 4 * q' + 4 := by omega
            have em : m = 4 * (q' + 2) + 1 := by omega
            rw [em1, em4, em5, em, ha4q (q' + 1), ha1q (q' + 1), ha4q q', ha1q (q' + 2)]
            push_cast
            ring
        · have e2 : m = 4 * (q + 1) + 2 := by omega
          have e1 : m - 1 = 4 * (q + 1) + 1 := by omega
          have e4 : m - 4 = 4 * q + 2 := by omega
          have e5 : m - 5 = 4 * q + 1 := by omega
          rw [e1, e4, e5, e2, ha1q (q + 1), ha2q (q + 1), ha2q q, ha1q q]
          push_cast
          ring
        · have e3 : m = 4 * (q + 1) + 3 := by omega
          have e2 : m - 1 = 4 * (q + 1) + 2 := by omega
          have e5 : m - 4 = 4 * q + 3 := by omega
          have e4 : m - 5 = 4 * q + 2 := by omega
          rw [e2, e5, e4, e3, ha3q (q + 1), ha2q (q + 1), ha3q q, ha2q q]
          push_cast
          ring
        · have e4 : m = 4 * (q + 1) + 4 := by omega
          have e3 : m - 1 = 4 * (q + 1) + 3 := by omega
          have e5 : m - 4 = 4 * q + 4 := by omega
          have e4' : m - 5 = 4 * q + 3 := by omega
          rw [e3, e5, e4', e4, ha4q (q + 1), ha3q (q + 1), ha4q q, ha3q q]
          push_cast
          ring
  have hRHS : A047380 (n + 1) = A047380.P303040601324258645.a n := by
    simp [A047380]
  rw [hRHS]
  exact key n
