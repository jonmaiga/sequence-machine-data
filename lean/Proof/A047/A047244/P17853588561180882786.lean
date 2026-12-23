import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `Δ[round((2/3-n)²)]` -/
theorem A047244.P17853588561180882786.correct : A047244.P17853588561180882786.Spec := by
  intro n
  have hf0 : ∀ k : ℕ, P17853588561180882786.f1 (3 * k) =
      9 * (k : ℤ) ^ 2 - 4 * (k : ℤ) := by
    intro k
    simp only [P17853588561180882786.f1, SequenceMachineLib.memo_apply]
    unfold SequenceMachineLib.roundAway
    rw [if_pos (by positivity), Int.floor_eq_iff]
    constructor <;> push_cast <;> linarith
  have hf1 : ∀ k : ℕ, P17853588561180882786.f1 (3 * k + 1) =
      9 * (k : ℤ) ^ 2 + 2 * (k : ℤ) := by
    intro k
    simp only [P17853588561180882786.f1, SequenceMachineLib.memo_apply]
    unfold SequenceMachineLib.roundAway
    rw [if_pos (by positivity), Int.floor_eq_iff]
    constructor <;> push_cast <;> linarith
  have hf2 : ∀ k : ℕ, P17853588561180882786.f1 (3 * k + 2) =
      9 * (k : ℤ) ^ 2 + 8 * (k : ℤ) + 2 := by
    intro k
    simp only [P17853588561180882786.f1, SequenceMachineLib.memo_apply]
    unfold SequenceMachineLib.roundAway
    rw [if_pos (by positivity), Int.floor_eq_iff]
    constructor <;> push_cast <;> linarith
  have haf : ∀ m : ℕ, P17853588561180882786.a m =
      if m % 3 = 2 then 2 * (m : ℤ) - 1 else 2 * (m : ℤ) := by
    intro m
    have hm : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by
      have hlt := Nat.mod_lt m (show 0 < 3 by norm_num)
      omega
    rcases hm with hm | hm | hm
    · obtain ⟨k, rfl⟩ : ∃ k, m = 3 * k := ⟨m / 3, by omega⟩
      simp only [P17853588561180882786.a, SequenceMachineLib.memo_apply]
      rw [hf1 k, hf0 k, if_neg (by omega : ¬ (3 * k) % 3 = 2)]
      push_cast
      ring
    · obtain ⟨k, rfl⟩ : ∃ k, m = 3 * k + 1 := ⟨m / 3, by omega⟩
      have e : 3 * k + 1 + 1 = 3 * k + 2 := by ring
      simp only [P17853588561180882786.a, SequenceMachineLib.memo_apply]
      rw [e, hf2 k, hf1 k, if_neg (by omega : ¬ (3 * k + 1) % 3 = 2)]
      push_cast
      ring
    · obtain ⟨k, rfl⟩ : ∃ k, m = 3 * k + 2 := ⟨m / 3, by omega⟩
      have e : 3 * k + 2 + 1 = 3 * (k + 1) := by ring
      simp only [P17853588561180882786.a, SequenceMachineLib.memo_apply]
      rw [e, hf0 (k + 1), hf2 k, if_pos (by omega : (3 * k + 2) % 3 = 2)]
      push_cast
      ring
  have hb0 : P6841592920032044211.a 0 = 0 := by
    simp [P6841592920032044211.a, SequenceMachineLib.rec_of_lt]
  have hb1 : P6841592920032044211.a 1 = 2 := by
    simp [P6841592920032044211.a, SequenceMachineLib.rec_of_lt]
  have hb2 : P6841592920032044211.a 2 = 3 := by
    simp [P6841592920032044211.a, SequenceMachineLib.rec_of_lt]
  have hb3 : P6841592920032044211.a 3 = 6 := by
    simp [P6841592920032044211.a, SequenceMachineLib.rec_of_lt]
  have hrec : ∀ m : ℕ, 4 ≤ m → P6841592920032044211.a m =
      P6841592920032044211.a (m - 1) + P6841592920032044211.a (m - 3) -
        P6841592920032044211.a (m - 4) := by
    intro m hm
    have hlen : ([0, 2, 3, 6] : List ℤ).length ≤ m := hm
    have h := SequenceMachineLib.rec_of_le ([0, 2, 3, 6] : List ℤ)
      (fun m a => a (m - 1) + a (m - 3) - a (m - 4)) hlen
    have h1 : m - 1 < m := by omega
    have h3 : m - 3 < m := by omega
    have h4 : m - 4 < m := by omega
    simp only [P6841592920032044211.a]
    rw [h]
    simp [h1, h3, h4]
  have hmain : ∀ m : ℕ, P17853588561180882786.a m =
      P6841592920032044211.a m := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      by_cases hm4 : m < 4
      · interval_cases m
        · norm_num [haf 0, hb0]
        · norm_num [haf 1, hb1]
        · norm_num [haf 2, hb2]
        · norm_num [haf 3, hb3]
      · have hm4' : 4 ≤ m := by omega
        rw [hrec m hm4', ← ih (m - 1) (by omega), ← ih (m - 3) (by omega),
          ← ih (m - 4) (by omega), haf m, haf (m - 1), haf (m - 3), haf (m - 4)]
        split_ifs <;> omega
  rw [hmain n]
  simp [A047244]
