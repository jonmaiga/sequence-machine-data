import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[n+3-n%7]` -/
theorem A047318.P1083949189949955260.correct : A047318.P1083949189949955260.Spec := by
  intro n
  classical
  have hf1 : ∀ j : ℕ, P1083949189949955260.f1 j =
      (j : ℤ) + 3 - ((j % 7 : ℕ) : ℤ) := by
    intro j
    simp only [P1083949189949955260.f1, SequenceMachineLib.memo_apply]
  have hp_iff : ∀ x : ℕ, (∀ j, P1083949189949955260.f1 j ≠ (x : ℤ)) ↔ x % 7 ≠ 3 := by
    intro x
    constructor
    · intro h hx
      apply h x
      rw [hf1 x]
      omega
    · intro hx j hj
      rw [hf1 j] at hj
      omega
  have ha_eq : ∀ k : ℕ, P1083949189949955260.a k =
      Nat.nth (fun x => ∀ j, P1083949189949955260.f1 j ≠ (x : ℤ)) k := by
    intro k
    simp only [P1083949189949955260.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
  have hcount : ∀ m : ℕ,
      Nat.count (fun x => ∀ j, P1083949189949955260.f1 j ≠ (x : ℤ)) m =
        m - (m + 3) / 7 := by
    intro m
    induction m with
    | zero => simp
    | succ m IH =>
      rw [Nat.count_succ, IH]
      by_cases hm : m % 7 = 3
      · have hpm : ¬ ∀ j, P1083949189949955260.f1 j ≠ (m : ℤ) :=
          fun hp => (hp_iff m).mp hp hm
        rw [if_neg hpm]
        omega
      · have hpm : ∀ j, P1083949189949955260.f1 j ≠ (m : ℤ) := (hp_iff m).mpr hm
        rw [if_pos hpm]
        omega
  have hpC : ∀ j, P1083949189949955260.f1 j ≠ ((n + (n + 3) / 6 : ℕ) : ℤ) :=
    (hp_iff _).mpr (by omega)
  have hcountC : Nat.count (fun x => ∀ j, P1083949189949955260.f1 j ≠ (x : ℤ))
      (n + (n + 3) / 6) = n := by
    rw [hcount]
    omega
  have hnth : Nat.nth (fun x => ∀ j, P1083949189949955260.f1 j ≠ (x : ℤ)) n =
      n + (n + 3) / 6 := by
    have h := Nat.nth_count (p := fun x => ∀ j, P1083949189949955260.f1 j ≠ (x : ℤ)) hpC
    rw [hcountC] at h
    exact h
  have hfloor : ⌊((n : ℤ) - 3 : ℚ) / 6⌋ = (((n + 3) / 6 : ℕ) : ℤ) - 1 := by
    set q := (n + 3) / 6 with hqdef
    have hlowN : 6 * q ≤ n + 3 := by omega
    have hhighN : n + 3 < 6 * q + 6 := by omega
    have hlowQ : (6 : ℚ) * (q : ℚ) ≤ (n : ℚ) + 3 := by
      exact_mod_cast hlowN
    have hhighQ : (n : ℚ) + 3 < (6 : ℚ) * (q : ℚ) + 6 := by
      exact_mod_cast hhighN
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  rw [ha_eq n, hnth]
  show (((n + (n + 3) / 6 : ℕ) : ℤ)) = (n + 1 : ℤ) + ⌊((n : ℤ) - 3 : ℚ) / 6⌋
  rw [hfloor]
  push_cast
  ring
