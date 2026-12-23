import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `Δ[round((1/6-n)²)]` -/
theorem A047268.P3172941456738432246.correct : A047268.P3172941456738432246.Spec := by
  intro n
  have hf_eq : ∀ m : ℕ, P3172941456738432246.f1 m =
      ⌊((1 / 6 - (m : ℚ)) ^ 2 + 1 / 2)⌋ := by
    intro m
    simp only [P3172941456738432246.f1, SequenceMachineLib.memo_apply]
    unfold SequenceMachineLib.roundAway
    rw [if_pos (sq_nonneg _)]
  have hf0 : ∀ k : ℕ, P3172941456738432246.f1 (3 * k) =
      9 * (k : ℤ) ^ 2 - (k : ℤ) := by
    intro k
    rw [hf_eq, Int.floor_eq_iff]
    push_cast
    constructor <;> nlinarith
  have hf1 : ∀ k : ℕ, P3172941456738432246.f1 (3 * k + 1) =
      9 * (k : ℤ) ^ 2 + 5 * (k : ℤ) + 1 := by
    intro k
    rw [hf_eq, Int.floor_eq_iff]
    push_cast
    constructor <;> nlinarith
  have hf2 : ∀ k : ℕ, P3172941456738432246.f1 (3 * k + 2) =
      9 * (k : ℤ) ^ 2 + 11 * (k : ℤ) + 3 := by
    intro k
    rw [hf_eq, Int.floor_eq_iff]
    push_cast
    constructor <;> nlinarith
  have ha : ∀ m : ℕ, P3172941456738432246.a m =
      if m % 3 = 1 then 2 * (m : ℤ) else 2 * (m : ℤ) + 1 := by
    intro m
    obtain ⟨k, hk⟩ : ∃ k, m = 3 * k ∨ m = 3 * k + 1 ∨ m = 3 * k + 2 := by
      refine ⟨m / 3, ?_⟩
      have hdiv := Nat.mod_add_div m 3
      have hlt : m % 3 < 3 := Nat.mod_lt _ (by norm_num)
      omega
    rcases hk with rfl | rfl | rfl
    · simp only [P3172941456738432246.a, SequenceMachineLib.memo_apply]
      rw [hf1 k, hf0 k, if_neg (by omega)]
      push_cast
      ring
    · simp only [P3172941456738432246.a, SequenceMachineLib.memo_apply]
      have e : P3172941456738432246.f1 (3 * k + 1 + 1) =
          9 * (k : ℤ) ^ 2 + 11 * (k : ℤ) + 3 := by
        have h := hf2 k
        rw [show 3 * k + 2 = 3 * k + 1 + 1 by ring] at h
        exact h
      rw [e, hf1 k, if_pos (by omega)]
      push_cast
      ring
    · simp only [P3172941456738432246.a, SequenceMachineLib.memo_apply]
      have e : P3172941456738432246.f1 (3 * k + 2 + 1) =
          9 * ((k : ℤ) + 1) ^ 2 - ((k : ℤ) + 1) := by
        have h := hf0 (k + 1)
        rw [show 3 * (k + 1) = 3 * k + 2 + 1 by ring] at h
        push_cast at h
        exact h
      rw [e, hf2 k, if_neg (by omega)]
      push_cast
      ring
  have hb0 : A047268.P1846918975062122750.a 0 = 1 := SequenceMachineLib.rec_of_lt ([1, 2, 5, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (by decide)
  have hb1 : A047268.P1846918975062122750.a 1 = 2 := SequenceMachineLib.rec_of_lt ([1, 2, 5, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (by decide)
  have hb2 : A047268.P1846918975062122750.a 2 = 5 := SequenceMachineLib.rec_of_lt ([1, 2, 5, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (by decide)
  have hb3 : A047268.P1846918975062122750.a 3 = 7 := SequenceMachineLib.rec_of_lt ([1, 2, 5, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (by decide)
  have hb : ∀ m : ℕ, A047268.P1846918975062122750.a m =
      if m % 3 = 1 then 2 * (m : ℤ) else 2 * (m : ℤ) + 1 := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      by_cases hm : m < 4
      · interval_cases m <;> simp only [hb0, hb1, hb2, hb3] <;> norm_num
      · have hlen : ([1, 2, 5, 7] : List ℤ).length ≤ m := by
          show 4 ≤ m
          omega
        have hrec : A047268.P1846918975062122750.a m =
            A047268.P1846918975062122750.a (m - 1) +
            A047268.P1846918975062122750.a (m - 3) -
            A047268.P1846918975062122750.a (m - 4) := by
          have h := SequenceMachineLib.rec_of_le ([1, 2, 5, 7] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) hlen
          simp only [A047268.P1846918975062122750.a]
          rw [h]
          simp [show m - 1 < m by omega, show m - 3 < m by omega, show m - 4 < m by omega]
        have ih1 := ih (m - 1) (by omega)
        have ih3 := ih (m - 3) (by omega)
        have ih4 := ih (m - 4) (by omega)
        rw [hrec, ih1, ih3, ih4]
        split_ifs <;> omega
  rw [ha n]
  have hR : A047268 (n + 1) = A047268.P1846918975062122750.a n := by
    simp only [A047268, Nat.add_sub_cancel]
  rw [hR, hb n]
