import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[(4^dr(n))%7]-1` -/
theorem A047289.P11020792223328137725.correct : A047289.P11020792223328137725.Spec := by
  intro n
  have hpoint : ∀ j : ℕ, P11020792223328137725.f1 j =
      (if j % 3 = 0 then 1 else if j % 3 = 1 then 4 else 2) := by
    intro j
    obtain ⟨q, r, hr, hj⟩ : ∃ q r : ℕ, r < 9 ∧ j = 9 * q + r := by
      refine ⟨j / 9, j % 9, Nat.mod_lt _ (by norm_num), ?_⟩
      omega
    subst hj
    by_cases hz : 9 * q + r = 0
    · have hq : q = 0 := by omega
      have hrr : r = 0 := by omega
      subst hq
      subst hrr
      norm_num [P11020792223328137725.f1, SequenceMachineLib.digitalRoot]
    · have hdig : SequenceMachineLib.digitalRoot (((9 * q + r : ℕ) : ℤ)) =
          1 + (9 * q + r - 1) % 9 := by
        unfold SequenceMachineLib.digitalRoot
        rw [if_neg (show (((9 * q + r : ℕ) : ℤ)) ≠ 0 from by exact_mod_cast hz),
          Int.natAbs_natCast]
      have hf : P11020792223328137725.f1 (9 * q + r) =
          4 ^ (1 + (9 * q + r - 1) % 9) % 7 := by
        simp only [P11020792223328137725.f1, SequenceMachineLib.memo_apply]
        rw [hdig]
      rw [hf]
      by_cases hr0 : r = 0
      · subst hr0
        have hq1 : 1 ≤ q := by omega
        have hm9 : (9 * q + 0 - 1) % 9 = 8 := by omega
        have hm3 : (9 * q + 0) % 3 = 0 := by omega
        rw [hm9, hm3]
        norm_num
      · have hr1 : 1 ≤ r := by omega
        have hm9 : (9 * q + r - 1) % 9 = r - 1 := by omega
        have hm3 : (9 * q + r) % 3 = r % 3 := by omega
        rw [hm9, hm3]
        interval_cases r <;> norm_num
  have hf0 : P11020792223328137725.f1 0 = 1 := by
    rw [hpoint 0]
    norm_num
  have hf1 : P11020792223328137725.f1 1 = 4 := by
    rw [hpoint 1]
    norm_num
  have hf2 : P11020792223328137725.f1 2 = 2 := by
    rw [hpoint 2]
    norm_num
  have hf3 : P11020792223328137725.f1 3 = 1 := by
    rw [hpoint 3]
    norm_num
  have hstepL : ∀ k : ℕ, 1 ≤ k → P11020792223328137725.a k =
      P11020792223328137725.a (k - 1) + (P11020792223328137725.f1 k : ℤ) := by
    intro k hk
    have hk1 : k - 1 + 1 = k := by omega
    simp only [P11020792223328137725.a, SequenceMachineLib.memo_apply]
    rw [hk1, Finset.sum_range_succ]
    push_cast
    ring
  have hstepB : ∀ k : ℕ, 4 ≤ k → A047289.P5125561655512386469.a k =
      A047289.P5125561655512386469.a (k - 1) + A047289.P5125561655512386469.a (k - 3) -
        A047289.P5125561655512386469.a (k - 4) := by
    intro k hk
    unfold A047289.P5125561655512386469.a
    rw [SequenceMachineLib.rec_of_le _ _
      (show ([0, 4, 6, 7] : List ℤ).length ≤ k from hk)]
    dsimp only
    rw [if_pos (show k - 1 < k by omega), if_pos (show k - 3 < k by omega),
      if_pos (show k - 4 < k by omega)]
  have hb0 : A047289.P5125561655512386469.a 0 = 0 := by
    unfold A047289.P5125561655512386469.a
    rw [SequenceMachineLib.rec_of_lt _ _
      (show (0 : ℕ) < ([0, 4, 6, 7] : List ℤ).length by decide)]
    rfl
  have hb1 : A047289.P5125561655512386469.a 1 = 4 := by
    unfold A047289.P5125561655512386469.a
    rw [SequenceMachineLib.rec_of_lt _ _
      (show (1 : ℕ) < ([0, 4, 6, 7] : List ℤ).length by decide)]
    rfl
  have hb2 : A047289.P5125561655512386469.a 2 = 6 := by
    unfold A047289.P5125561655512386469.a
    rw [SequenceMachineLib.rec_of_lt _ _
      (show (2 : ℕ) < ([0, 4, 6, 7] : List ℤ).length by decide)]
    rfl
  have hb3 : A047289.P5125561655512386469.a 3 = 7 := by
    unfold A047289.P5125561655512386469.a
    rw [SequenceMachineLib.rec_of_lt _ _
      (show (3 : ℕ) < ([0, 4, 6, 7] : List ℤ).length by decide)]
    rfl
  have ha0 : P11020792223328137725.a 0 = 0 := by
    simp [P11020792223328137725.a, hf0]
  have ha1 : P11020792223328137725.a 1 = 4 := by
    have h := hstepL 1 (by norm_num)
    simpa [ha0, hf1] using h
  have ha2 : P11020792223328137725.a 2 = 6 := by
    have h := hstepL 2 (by norm_num)
    simpa [ha1, hf2] using h
  have ha3 : P11020792223328137725.a 3 = 7 := by
    have h := hstepL 3 (by norm_num)
    simpa [ha2, hf3] using h
  have key : ∀ m : ℕ, P11020792223328137725.a m =
      A047289.P5125561655512386469.a m := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      by_cases hm : m < 4
      · interval_cases m <;> first
          | rw [ha0, hb0]
          | rw [ha1, hb1]
          | rw [ha2, hb2]
          | rw [ha3, hb3]
      · have hm4 : 4 ≤ m := by omega
        rw [hstepB m hm4, ← ih (m - 1) (by omega), ← ih (m - 3) (by omega),
          ← ih (m - 4) (by omega)]
        rw [hstepL m (by omega)]
        have h3 : P11020792223328137725.a (m - 3) =
            P11020792223328137725.a (m - 4) +
              (P11020792223328137725.f1 (m - 3) : ℤ) := by
          have h := hstepL (m - 3) (by omega)
          have he : m - 3 - 1 = m - 4 := by omega
          rwa [he] at h
        rw [h3]
        have hper : P11020792223328137725.f1 m =
            P11020792223328137725.f1 (m - 3) := by
          rw [hpoint m, hpoint (m - 3)]
          have hmod : m % 3 = (m - 3) % 3 := by omega
          rw [hmod]
        rw [hper]
        ring
  rw [key n]
  simp [A047289]
