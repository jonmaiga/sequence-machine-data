import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `record[2*n+1-n²%8]` -/
theorem A047396.P10990917333786238319.correct : A047396.P10990917333786238319.Spec := by
  have hf0 : ∀ k : ℕ, P10990917333786238319.f1 (4 * k) = 8 * (k : ℤ) + 1 := by
    intro k
    have hmod : (4 * k) ^ 2 % 8 = 0 := by
      have e : (4 * k) ^ 2 = 8 * (2 * k ^ 2) := by ring
      rw [e]
      omega
    simp only [P10990917333786238319.f1, SequenceMachineLib.memo_apply, hmod]
    push_cast
    ring
  have hf1 : ∀ k : ℕ, P10990917333786238319.f1 (4 * k + 1) = 8 * (k : ℤ) + 2 := by
    intro k
    have hmod : (4 * k + 1) ^ 2 % 8 = 1 := by
      have e : (4 * k + 1) ^ 2 = 8 * (2 * k ^ 2 + k) + 1 := by ring
      rw [e]
      omega
    simp only [P10990917333786238319.f1, SequenceMachineLib.memo_apply, hmod]
    push_cast
    ring
  have hf2 : ∀ k : ℕ, P10990917333786238319.f1 (4 * k + 2) = 8 * (k : ℤ) + 1 := by
    intro k
    have hmod : (4 * k + 2) ^ 2 % 8 = 4 := by
      have e : (4 * k + 2) ^ 2 = 8 * (2 * k ^ 2 + 2 * k) + 4 := by ring
      rw [e]
      omega
    simp only [P10990917333786238319.f1, SequenceMachineLib.memo_apply, hmod]
    push_cast
    ring
  have hf3 : ∀ k : ℕ, P10990917333786238319.f1 (4 * k + 3) = 8 * (k : ℤ) + 6 := by
    intro k
    have hmod : (4 * k + 3) ^ 2 % 8 = 1 := by
      have e : (4 * k + 3) ^ 2 = 8 * (2 * k ^ 2 + 3 * k + 1) + 1 := by ring
      rw [e]
      omega
    simp only [P10990917333786238319.f1, SequenceMachineLib.memo_apply, hmod]
    push_cast
    ring
  have hub : ∀ x : ℕ, P10990917333786238319.f1 x ≤ 2 * (x : ℤ) + 1 := by
    intro x
    simp only [P10990917333786238319.f1, SequenceMachineLib.memo_apply]
    have hnn : (0 : ℤ) ≤ (((x ^ 2 % 8 : ℕ)) : ℤ) := by positivity
    linarith
  have hP : ∀ j : ℕ, (∀ l < j, P10990917333786238319.f1 l < P10990917333786238319.f1 j) ↔ j % 4 ≠ 2 := by
    intro j
    constructor
    · intro hlt
      by_contra hj
      obtain ⟨k, rfl⟩ : ∃ k, j = 4 * k + 2 := ⟨j / 4, by omega⟩
      have hlt1 := hlt (4 * k + 1) (by omega)
      rw [hf1 k, hf2 k] at hlt1
      linarith
    · intro hj l hl
      have hfj : 2 * (j : ℤ) ≤ P10990917333786238319.f1 j := by
        obtain ⟨k, hk | hk | hk | hk⟩ : ∃ k, j = 4 * k ∨ j = 4 * k + 1 ∨ j = 4 * k + 2 ∨ j = 4 * k + 3 := ⟨j / 4, by omega⟩
        · rw [hk, hf0 k]
          push_cast
          linarith
        · rw [hk, hf1 k]
          push_cast
          linarith
        · exfalso
          apply hj
          omega
        · rw [hk, hf3 k]
          push_cast
          linarith
      have hfl := hub l
      have hl1 : (l : ℤ) + 1 ≤ (j : ℤ) := by omega
      linarith
  have hq0 : ∀ k : ℕ, (4 * k) % 4 ≠ 2 := by
    intro k
    omega
  have hq1 : ∀ k : ℕ, (4 * k + 1) % 4 ≠ 2 := by
    intro k
    omega
  have hq2 : ∀ k : ℕ, ¬ ((4 * k + 2) % 4 ≠ 2) := by
    intro k
    omega
  have hq3 : ∀ k : ℕ, (4 * k + 3) % 4 ≠ 2 := by
    intro k
    omega
  have hcount0 : ∀ k : ℕ, Nat.count (fun j : ℕ => j % 4 ≠ 2) (4 * k) = 3 * k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have e4 : 4 * (k + 1) = (4 * k + 3) + 1 := by ring
      have e3 : 4 * k + 3 = (4 * k + 2) + 1 := by ring
      have e2 : 4 * k + 2 = (4 * k + 1) + 1 := by ring
      have e1 : 4 * k + 1 = (4 * k) + 1 := by ring
      rw [e4, Nat.count_succ, if_pos (hq3 k), e3, Nat.count_succ, if_neg (hq2 k), e2, Nat.count_succ, if_pos (hq1 k), e1, Nat.count_succ, if_pos (hq0 k), ih]
      ring
  have hcount1 : ∀ k : ℕ, Nat.count (fun j : ℕ => j % 4 ≠ 2) (4 * k + 1) = 3 * k + 1 := by
    intro k
    rw [Nat.count_succ, if_pos (hq0 k), hcount0 k]
  have hcount3 : ∀ k : ℕ, Nat.count (fun j : ℕ => j % 4 ≠ 2) (4 * k + 3) = 3 * k + 2 := by
    intro k
    rw [show 4 * k + 3 = (4 * k + 2) + 1 by ring, Nat.count_succ, if_neg (hq2 k), show 4 * k + 2 = (4 * k + 1) + 1 by ring, Nat.count_succ, if_pos (hq1 k), hcount1 k]
  have hnth0 : ∀ k : ℕ, Nat.nth (fun j : ℕ => j % 4 ≠ 2) (3 * k) = 4 * k := by
    intro k
    have h : Nat.nth (fun j : ℕ => j % 4 ≠ 2) (Nat.count (fun j : ℕ => j % 4 ≠ 2) (4 * k)) = 4 * k := Nat.nth_count (hq0 k)
    rw [hcount0 k] at h
    exact h
  have hnth1 : ∀ k : ℕ, Nat.nth (fun j : ℕ => j % 4 ≠ 2) (3 * k + 1) = 4 * k + 1 := by
    intro k
    have h : Nat.nth (fun j : ℕ => j % 4 ≠ 2) (Nat.count (fun j : ℕ => j % 4 ≠ 2) (4 * k + 1)) = 4 * k + 1 := Nat.nth_count (hq1 k)
    rw [hcount1 k] at h
    exact h
  have hnth2 : ∀ k : ℕ, Nat.nth (fun j : ℕ => j % 4 ≠ 2) (3 * k + 2) = 4 * k + 3 := by
    intro k
    have h : Nat.nth (fun j : ℕ => j % 4 ≠ 2) (Nat.count (fun j : ℕ => j % 4 ≠ 2) (4 * k + 3)) = 4 * k + 3 := Nat.nth_count (hq3 k)
    rw [hcount3 k] at h
    exact h
  have ha_eq : ∀ m : ℕ, P10990917333786238319.a m = P10990917333786238319.f1 (Nat.nth (fun j : ℕ => j % 4 ≠ 2) m) := by
    intro m
    simp only [P10990917333786238319.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq, hP]
  have ha0 : ∀ k : ℕ, P10990917333786238319.a (3 * k) = 8 * (k : ℤ) + 1 := by
    intro k
    rw [ha_eq, hnth0 k, hf0 k]
  have ha1 : ∀ k : ℕ, P10990917333786238319.a (3 * k + 1) = 8 * (k : ℤ) + 2 := by
    intro k
    rw [ha_eq, hnth1 k, hf1 k]
  have ha2 : ∀ k : ℕ, P10990917333786238319.a (3 * k + 2) = 8 * (k : ℤ) + 6 := by
    intro k
    rw [ha_eq, hnth2 k, hf3 k]
  have hb_rec : ∀ n : ℕ, 4 ≤ n →
      A047396.P3219746775049119401.a n =
      A047396.P3219746775049119401.a (n - 1) + A047396.P3219746775049119401.a (n - 3) - A047396.P3219746775049119401.a (n - 4) := by
    intro n hn
    have hle : ([1, 2, 6, 9] : List ℤ).length ≤ n := by simpa using hn
    have h := SequenceMachineLib.rec_of_le ([1, 2, 6, 9] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) hle
    simp only [A047396.P3219746775049119401.a]
    rw [h]
    dsimp only
    rw [if_pos (show n - 1 < n by omega), if_pos (show n - 3 < n by omega), if_pos (show n - 4 < n by omega)]
  have hb0 : A047396.P3219746775049119401.a 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (n := 0) ([1, 2, 6, 9] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (by simp)
    simp only [A047396.P3219746775049119401.a]
    rw [h]
    simp
  have hb1 : A047396.P3219746775049119401.a 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt (n := 1) ([1, 2, 6, 9] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (by simp)
    simp only [A047396.P3219746775049119401.a]
    rw [h]
    simp
  have hb2 : A047396.P3219746775049119401.a 2 = 6 := by
    have h := SequenceMachineLib.rec_of_lt (n := 2) ([1, 2, 6, 9] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (by simp)
    simp only [A047396.P3219746775049119401.a]
    rw [h]
    simp
  have hb3 : A047396.P3219746775049119401.a 3 = 9 := by
    have h := SequenceMachineLib.rec_of_lt (n := 3) ([1, 2, 6, 9] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (by simp)
    simp only [A047396.P3219746775049119401.a]
    rw [h]
    simp
  have hEq : ∀ n : ℕ, A047396.P3219746775049119401.a n = P10990917333786238319.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn4 : n < 4
      · interval_cases n
        · rw [hb0]
          simpa using (ha0 0).symm
        · rw [hb1]
          simpa using (ha1 0).symm
        · rw [hb2]
          simpa using (ha2 0).symm
        · rw [hb3]
          simpa using (ha0 1).symm
      · have hn4' : 4 ≤ n := by omega
        rw [hb_rec n hn4', ih (n - 1) (by omega), ih (n - 3) (by omega), ih (n - 4) (by omega)]
        obtain ⟨k, hk | hk | hk⟩ : ∃ k, n = 3 * k ∨ n = 3 * k + 1 ∨ n = 3 * k + 2 := ⟨n / 3, by omega⟩
        · have hk2 : 2 ≤ k := by omega
          have e1 : 3 * k - 1 = 3 * (k - 1) + 2 := by omega
          have e3 : 3 * k - 3 = 3 * (k - 1) := by omega
          have e4 : 3 * k - 4 = 3 * (k - 2) + 2 := by omega
          have hc1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
          have hc2 : ((k - 2 : ℕ) : ℤ) = (k : ℤ) - 2 := by omega
          rw [hk, e1, e3, e4, ha2 (k - 1), ha0 (k - 1), ha2 (k - 2), ha0 k, hc1, hc2]
          ring
        · have hk1 : 1 ≤ k := by omega
          have e1 : 3 * k + 1 - 1 = 3 * k := by omega
          have e3 : 3 * k + 1 - 3 = 3 * (k - 1) + 1 := by omega
          have e4 : 3 * k + 1 - 4 = 3 * (k - 1) := by omega
          have hc1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
          rw [hk, e1, e3, e4, ha0 k, ha1 (k - 1), ha0 (k - 1), ha1 k, hc1]
          ring
        · have hk1 : 1 ≤ k := by omega
          have e1 : 3 * k + 2 - 1 = 3 * k + 1 := by omega
          have e3 : 3 * k + 2 - 3 = 3 * (k - 1) + 2 := by omega
          have e4 : 3 * k + 2 - 4 = 3 * (k - 1) + 1 := by omega
          have hc1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
          rw [hk, e1, e3, e4, ha1 k, ha2 (k - 1), ha1 (k - 1), ha2 k, hc1]
          ring
  intro n
  simp only [A047396, Nat.add_sub_cancel]
  exact (hEq n).symm
