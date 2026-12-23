import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[char[∑[((n+1)%3)²]]+1]` -/
theorem A047309.P1993439888983341860.correct : A047309.P1993439888983341860.Spec := by
  intro n
  have hf3 : ∀ k, P1993439888983341860.f3 k = ((k + 1) % 3) ^ 2 := by
    intro k
    simp [P1993439888983341860.f3]
  have hf2_succ : ∀ k, P1993439888983341860.f2 (k + 1) =
      P1993439888983341860.f2 k + P1993439888983341860.f3 (k + 1) := by
    intro k
    simp only [P1993439888983341860.f2, SequenceMachineLib.memo_apply]
    rw [Finset.sum_range_succ]
  have ha_succ : ∀ k, P1993439888983341860.a (k + 1) =
      P1993439888983341860.a k + P1993439888983341860.f1 (k + 1) := by
    intro k
    simp only [P1993439888983341860.a, SequenceMachineLib.memo_apply]
    rw [Finset.sum_range_succ]
  have hf2_0 : P1993439888983341860.f2 0 = 1 := by
    simp only [P1993439888983341860.f2, SequenceMachineLib.memo_apply]
    simp [Finset.sum_range_succ, hf3]
  have hf3_1 : P1993439888983341860.f3 1 = 4 := by simp [hf3]
  have hf3_2 : P1993439888983341860.f3 2 = 0 := by simp [hf3]
  have hf2_1 : P1993439888983341860.f2 1 = 5 := by
    have h : P1993439888983341860.f2 1 =
        P1993439888983341860.f2 0 + P1993439888983341860.f3 1 := hf2_succ 0
    rw [hf2_0, hf3_1] at h
    exact h
  have hf2_2 : P1993439888983341860.f2 2 = 5 := by
    have h : P1993439888983341860.f2 2 =
        P1993439888983341860.f2 1 + P1993439888983341860.f3 2 := hf2_succ 1
    rw [hf2_1, hf3_2] at h
    exact h
  have hf3_3 : ∀ t, P1993439888983341860.f3 (3 * t + 3) = 1 := by
    intro t
    simp [hf3, show (3 * t + 3 + 1) % 3 = 1 by omega]
  have hf3_4 : ∀ t, P1993439888983341860.f3 (3 * t + 4) = 4 := by
    intro t
    simp [hf3, show (3 * t + 4 + 1) % 3 = 2 by omega]
  have hf3_5 : ∀ t, P1993439888983341860.f3 (3 * t + 5) = 0 := by
    intro t
    simp [hf3, show (3 * t + 5 + 1) % 3 = 0 by omega]
  have hf2_triple : ∀ t, P1993439888983341860.f2 (3 * t) = 5 * t + 1 ∧
      P1993439888983341860.f2 (3 * t + 1) = 5 * t + 5 ∧
      P1993439888983341860.f2 (3 * t + 2) = 5 * t + 5 := by
    intro t
    induction t with
    | zero =>
      exact ⟨by simpa using hf2_0, by simpa using hf2_1, by simpa using hf2_2⟩
    | succ t IH =>
      obtain ⟨h0, h1, h2⟩ := IH
      have s0 : P1993439888983341860.f2 (3 * t + 3) = 5 * (t + 1) + 1 := by
        have hs := hf2_succ (3 * t + 2)
        have e : 3 * t + 2 + 1 = 3 * t + 3 := by ring
        rw [e, h2, hf3_3 t] at hs
        omega
      have s1 : P1993439888983341860.f2 (3 * t + 4) = 5 * (t + 1) + 5 := by
        have hs := hf2_succ (3 * t + 3)
        have e : 3 * t + 3 + 1 = 3 * t + 4 := by ring
        rw [e, s0, hf3_4 t] at hs
        omega
      have s2 : P1993439888983341860.f2 (3 * t + 5) = 5 * (t + 1) + 5 := by
        have hs := hf2_succ (3 * t + 4)
        have e : 3 * t + 4 + 1 = 3 * t + 5 := by ring
        rw [e, s1, hf3_5 t] at hs
        omega
      refine ⟨?_, ?_, ?_⟩
      · have e : 3 * (t + 1) = 3 * t + 3 := by ring
        rw [e]
        exact s0
      · have e : 3 * (t + 1) + 1 = 3 * t + 4 := by ring
        rw [e]
        exact s1
      · have e : 3 * (t + 1) + 2 = 3 * t + 5 := by ring
        rw [e]
        exact s2
  have hmem : ∀ k, (∃ j, P1993439888983341860.f2 j = k) ↔
      (k % 5 = 1 ∨ (k % 5 = 0 ∧ 5 ≤ k)) := by
    intro k
    constructor
    · rintro ⟨j, hj⟩
      have hr : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
      rcases hr with h | h | h
      · have hjeq : j = 3 * (j / 3) := by omega
        have hf := (hf2_triple (j / 3)).1
        rw [hjeq, hf] at hj
        left
        omega
      · have hjeq : j = 3 * (j / 3) + 1 := by omega
        have hf := (hf2_triple (j / 3)).2.1
        rw [hjeq, hf] at hj
        right
        constructor <;> omega
      · have hjeq : j = 3 * (j / 3) + 2 := by omega
        have hf := (hf2_triple (j / 3)).2.2
        rw [hjeq, hf] at hj
        right
        constructor <;> omega
    · intro hk
      rcases hk with hk | hk
      · refine ⟨3 * (k / 5), ?_⟩
        rw [(hf2_triple (k / 5)).1]
        omega
      · obtain ⟨hk0, hkge⟩ := hk
        refine ⟨3 * (k / 5 - 1) + 1, ?_⟩
        rw [(hf2_triple (k / 5 - 1)).2.1]
        omega
  have hf1_of_pos : ∀ k, (∃ j, P1993439888983341860.f2 j = k) →
      P1993439888983341860.f1 k = 2 := by
    intro k hk
    simp only [P1993439888983341860.f1, SequenceMachineLib.memo_apply]
    simp [hk]
  have hf1_of_neg : ∀ k, ¬ (∃ j, P1993439888983341860.f2 j = k) →
      P1993439888983341860.f1 k = 1 := by
    intro k hk
    simp only [P1993439888983341860.f1, SequenceMachineLib.memo_apply]
    simp [hk]
  have hf1_shift : ∀ n, 6 ≤ n →
      P1993439888983341860.f1 n = P1993439888983341860.f1 (n - 5) := by
    intro n hn
    have hequiv : (∃ j, P1993439888983341860.f2 j = n) ↔
        (∃ j, P1993439888983341860.f2 j = n - 5) := by
      rw [hmem n, hmem (n - 5)]
      constructor
      · intro h
        rcases h with h | h
        · left
          omega
        · obtain ⟨h1, h2⟩ := h
          right
          constructor <;> omega
      · intro h
        rcases h with h | h
        · left
          omega
        · obtain ⟨h1, h2⟩ := h
          right
          constructor <;> omega
    by_cases h : ∃ j, P1993439888983341860.f2 j = n
    · rw [hf1_of_pos n h, hf1_of_pos (n - 5) (hequiv.mp h)]
    · rw [hf1_of_neg n h, hf1_of_neg (n - 5) (fun hh => h (hequiv.mpr hh))]
  have hf1_0 : P1993439888983341860.f1 0 = 1 := by
    apply hf1_of_neg
    intro hex
    have h := (hmem 0).mp hex
    norm_num at h
  have hf1_1 : P1993439888983341860.f1 1 = 2 := by
    apply hf1_of_pos
    exact (hmem 1).mpr (Or.inl (by norm_num))
  have hf1_2 : P1993439888983341860.f1 2 = 1 := by
    apply hf1_of_neg
    intro hex
    have h := (hmem 2).mp hex
    norm_num at h
  have hf1_3 : P1993439888983341860.f1 3 = 1 := by
    apply hf1_of_neg
    intro hex
    have h := (hmem 3).mp hex
    norm_num at h
  have hf1_4 : P1993439888983341860.f1 4 = 1 := by
    apply hf1_of_neg
    intro hex
    have h := (hmem 4).mp hex
    norm_num at h
  have hf1_5 : P1993439888983341860.f1 5 = 2 := by
    apply hf1_of_pos
    exact (hmem 5).mpr (Or.inr ⟨by norm_num, by norm_num⟩)
  have ha0 : P1993439888983341860.a 0 = 1 := by
    simp only [P1993439888983341860.a, SequenceMachineLib.memo_apply]
    simp [Finset.sum_range_succ, hf1_0]
  have ha1 : P1993439888983341860.a 1 = 3 := by
    have h : P1993439888983341860.a 1 =
        P1993439888983341860.a 0 + P1993439888983341860.f1 1 := ha_succ 0
    rw [ha0, hf1_1] at h
    exact h
  have ha2 : P1993439888983341860.a 2 = 4 := by
    have h : P1993439888983341860.a 2 =
        P1993439888983341860.a 1 + P1993439888983341860.f1 2 := ha_succ 1
    rw [ha1, hf1_2] at h
    exact h
  have ha3 : P1993439888983341860.a 3 = 5 := by
    have h : P1993439888983341860.a 3 =
        P1993439888983341860.a 2 + P1993439888983341860.f1 3 := ha_succ 2
    rw [ha2, hf1_3] at h
    exact h
  have ha4 : P1993439888983341860.a 4 = 6 := by
    have h : P1993439888983341860.a 4 =
        P1993439888983341860.a 3 + P1993439888983341860.f1 4 := ha_succ 3
    rw [ha3, hf1_4] at h
    exact h
  have ha5 : P1993439888983341860.a 5 = 8 := by
    have h : P1993439888983341860.a 5 =
        P1993439888983341860.a 4 + P1993439888983341860.f1 5 := ha_succ 4
    rw [ha4, hf1_5] at h
    exact h
  have hb0 : P17026201279636722837.a 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) ([1, 3, 4, 5, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) (n := 0) (by decide)
    simp only [P17026201279636722837.a]
    rw [h]
    simp
  have hb1 : P17026201279636722837.a 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) ([1, 3, 4, 5, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) (n := 1) (by decide)
    simp only [P17026201279636722837.a]
    rw [h]
    simp
  have hb2 : P17026201279636722837.a 2 = 4 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) ([1, 3, 4, 5, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) (n := 2) (by decide)
    simp only [P17026201279636722837.a]
    rw [h]
    simp
  have hb3 : P17026201279636722837.a 3 = 5 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) ([1, 3, 4, 5, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) (n := 3) (by decide)
    simp only [P17026201279636722837.a]
    rw [h]
    simp
  have hb4 : P17026201279636722837.a 4 = 6 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) ([1, 3, 4, 5, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) (n := 4) (by decide)
    simp only [P17026201279636722837.a]
    rw [h]
    simp
  have hb5 : P17026201279636722837.a 5 = 8 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) ([1, 3, 4, 5, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) (n := 5) (by decide)
    simp only [P17026201279636722837.a]
    rw [h]
    simp
  have hb_rec : ∀ n, 6 ≤ n → P17026201279636722837.a n =
      P17026201279636722837.a (n - 1) + P17026201279636722837.a (n - 5) -
      P17026201279636722837.a (n - 6) := by
    intro n hn
    have hlen : ([1, 3, 4, 5, 6, 8] : List ℤ).length ≤ n := by simpa using hn
    have h := SequenceMachineLib.rec_of_le ([1, 3, 4, 5, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) hlen
    simp only [P17026201279636722837.a]
    rw [h]
    simp [show n - 1 < n by omega, show n - 5 < n by omega, show n - 6 < n by omega]
  have hmain : ∀ n, (P1993439888983341860.a n : ℤ) =
      P17026201279636722837.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n IH =>
      by_cases hn : n < 6
      · interval_cases n
        · rw [ha0, hb0]
          norm_num
        · rw [ha1, hb1]
          norm_num
        · rw [ha2, hb2]
          norm_num
        · rw [ha3, hb3]
          norm_num
        · rw [ha4, hb4]
          norm_num
        · rw [ha5, hb5]
          norm_num
      · have hn6 : 6 ≤ n := by omega
        have IH1 := IH (n - 1) (by omega)
        have IH5 := IH (n - 5) (by omega)
        have IH6 := IH (n - 6) (by omega)
        have hrec := hb_rec n hn6
        have ha_n : P1993439888983341860.a n =
            P1993439888983341860.a (n - 1) + P1993439888983341860.f1 n := by
          have h := ha_succ (n - 1)
          have e : n - 1 + 1 = n := by omega
          rwa [e] at h
        have ha_n5 : P1993439888983341860.a (n - 5) =
            P1993439888983341860.a (n - 6) + P1993439888983341860.f1 (n - 5) := by
          have h := ha_succ (n - 6)
          have e : n - 6 + 1 = n - 5 := by omega
          rwa [e] at h
        have hshift := hf1_shift n hn6
        have c1 : (P1993439888983341860.a n : ℤ) =
            (P1993439888983341860.a (n - 1) : ℤ) +
            (P1993439888983341860.f1 n : ℤ) := by
          rw [ha_n]
          push_cast
          ring
        have c5 : (P1993439888983341860.a (n - 5) : ℤ) =
            (P1993439888983341860.a (n - 6) : ℤ) +
            (P1993439888983341860.f1 (n - 5) : ℤ) := by
          rw [ha_n5]
          push_cast
          ring
        have cshift : (P1993439888983341860.f1 n : ℤ) =
            (P1993439888983341860.f1 (n - 5) : ℤ) := by
          rw [hshift]
        rw [hrec, ← IH1, ← IH5, ← IH6, c1, c5, cshift]
        ring
  rw [hmain n]
  simp [A047309]
