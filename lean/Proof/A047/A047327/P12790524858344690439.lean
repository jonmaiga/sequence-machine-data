import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[n²%7+n]+2` -/
theorem A047327.P12790524858344690439.correct : A047327.P12790524858344690439.Spec := by
  classical
  intro n
  have hf : ∀ j, P12790524858344690439.f1 j = j ^ 2 % 7 + j := by
    intro j
    simp [P12790524858344690439.f1]
  have hiff : ∀ x : ℕ, (∀ j, P12790524858344690439.f1 j ≠ x) ↔
      x % 7 = 1 ∨ x % 7 = 3 ∨ x % 7 = 4 := by
    intro x
    constructor
    · intro hx
      by_contra hcon
      push_neg at hcon
      have hbound : x % 7 < 7 := Nat.mod_lt x (by norm_num)
      have hcases : x % 7 = 0 ∨ x % 7 = 2 ∨ x % 7 = 5 ∨ x % 7 = 6 := by omega
      rcases hcases with h | h | h | h
      · apply hx x
        rw [hf x]
        have hsq : x ^ 2 % 7 = 0 := by
          rw [pow_two, Nat.mul_mod, h]
        rw [hsq]
        simp
      · apply hx (x - 1)
        rw [hf (x - 1)]
        have h1 : (x - 1) % 7 = 1 := by omega
        have hsq : (x - 1) ^ 2 % 7 = 1 := by
          rw [pow_two, Nat.mul_mod, h1]
        rw [hsq]
        omega
      · apply hx (x - 2)
        rw [hf (x - 2)]
        have h1 : (x - 2) % 7 = 3 := by omega
        have hsq : (x - 2) ^ 2 % 7 = 2 := by
          rw [pow_two, Nat.mul_mod, h1]
        rw [hsq]
        omega
      · apply hx (x - 4)
        rw [hf (x - 4)]
        have h1 : (x - 4) % 7 = 2 := by omega
        have hsq : (x - 4) ^ 2 % 7 = 4 := by
          rw [pow_two, Nat.mul_mod, h1]
        rw [hsq]
        omega
    · intro hx j hj
      rw [hf j] at hj
      have hr : j % 7 = 0 ∨ j % 7 = 1 ∨ j % 7 = 2 ∨ j % 7 = 3 ∨
          j % 7 = 4 ∨ j % 7 = 5 ∨ j % 7 = 6 := by
        have hb := Nat.mod_lt j (show 0 < 7 by norm_num)
        omega
      rcases hr with h | h | h | h | h | h | h <;>
        rw [pow_two, Nat.mul_mod, h] at hj <;> norm_num at hj <;> omega
  have hcount : ∀ m : ℕ,
      Nat.count (fun x : ℕ => ∀ j, P12790524858344690439.f1 j ≠ x) m =
        3 * (m / 7) + (m % 7) / 2 + ((m % 7) + 2) / 7 - ((m % 7) + 1) / 7 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      have hr : m % 7 = 0 ∨ m % 7 = 1 ∨ m % 7 = 2 ∨ m % 7 = 3 ∨
          m % 7 = 4 ∨ m % 7 = 5 ∨ m % 7 = 6 := by
        have hb := Nat.mod_lt m (show 0 < 7 by norm_num)
        omega
      rcases hr with h | h | h | h | h | h | h
      · have hp : ¬ (∀ j, P12790524858344690439.f1 j ≠ m) := by
          intro hpall
          have hm := (hiff m).mp hpall
          omega
        rw [if_neg hp]
        omega
      · have hp : ∀ j, P12790524858344690439.f1 j ≠ m :=
          (hiff m).mpr (Or.inl h)
        rw [if_pos hp]
        omega
      · have hp : ¬ (∀ j, P12790524858344690439.f1 j ≠ m) := by
          intro hpall
          have hm := (hiff m).mp hpall
          omega
        rw [if_neg hp]
        omega
      · have hp : ∀ j, P12790524858344690439.f1 j ≠ m :=
          (hiff m).mpr (Or.inr (Or.inl h))
        rw [if_pos hp]
        omega
      · have hp : ∀ j, P12790524858344690439.f1 j ≠ m :=
          (hiff m).mpr (Or.inr (Or.inr h))
        rw [if_pos hp]
        omega
      · have hp : ¬ (∀ j, P12790524858344690439.f1 j ≠ m) := by
          intro hpall
          have hm := (hiff m).mp hpall
          omega
        rw [if_neg hp]
        omega
      · have hp : ¬ (∀ j, P12790524858344690439.f1 j ≠ m) := by
          intro hpall
          have hm := (hiff m).mp hpall
          omega
        rw [if_neg hp]
        omega
  have hstep : ∀ k, 3 ≤ k → A047327.P5576792846900131779.a k =
      A047327.P5576792846900131779.a (k - 3) + 7 := by
    intro k
    refine Nat.strong_induction_on k ?_
    intro k ih hk
    by_cases hk4 : k < 4
    · interval_cases k <;>
        norm_num [A047327.P5576792846900131779.a, SequenceMachineLib.rec_of_lt]
    · push_neg at hk4
      have hrec : A047327.P5576792846900131779.a k =
          A047327.P5576792846900131779.a (k - 1) +
            A047327.P5576792846900131779.a (k - 3) -
            A047327.P5576792846900131779.a (k - 4) := by
        simp only [A047327.P5576792846900131779.a]
        rw [SequenceMachineLib.rec_of_le _ _ (by show 4 ≤ k; omega)]
        have h1 : k - 1 < k := by omega
        have h3 : k - 3 < k := by omega
        have h4 : k - 4 < k := by omega
        simp [h1, h3, h4]
      have hprev := ih (k - 1) (by omega) (by omega)
      have hsub : k - 1 - 3 = k - 4 := by omega
      rw [hsub] at hprev
      rw [hrec, hprev]
      omega
  have hP : ∀ k, A047327.P5576792846900131779.a k =
      ((7 * (k / 3) + (k % 3) + 3 + ((k % 3) + 1) / 2 : ℕ) : ℤ) := by
    intro k
    refine Nat.strong_induction_on k ?_
    intro k ih
    by_cases hk : k < 3
    · interval_cases k <;>
        norm_num [A047327.P5576792846900131779.a, SequenceMachineLib.rec_of_lt]
    · push_neg at hk
      rw [hstep k hk, ih (k - 3) (by omega)]
      have hnat : (7 * ((k - 3) / 3) + ((k - 3) % 3) + 3 +
          (((k - 3) % 3) + 1) / 2) + 7 =
          7 * (k / 3) + (k % 3) + 3 + ((k % 3) + 1) / 2 := by omega
      exact_mod_cast hnat
  have hp_g : ∀ j, P12790524858344690439.f1 j ≠
      ((7 * (n / 3) + (n % 3) + 1 + ((n % 3) + 1) / 2 : ℕ)) := by
    apply (hiff _).mpr
    have hb : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by
      have hlt := Nat.mod_lt n (show 0 < 3 by norm_num)
      omega
    rcases hb with h | h | h <;> omega
  have hcount_g : Nat.count
      (fun x : ℕ => ∀ j, P12790524858344690439.f1 j ≠ x)
      (7 * (n / 3) + (n % 3) + 1 + ((n % 3) + 1) / 2) = n := by
    rw [hcount]
    have hb : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by
      have hlt := Nat.mod_lt n (show 0 < 3 by norm_num)
      omega
    rcases hb with h | h | h <;> omega
  have hnth : Nat.nth (fun x : ℕ => ∀ j, P12790524858344690439.f1 j ≠ x) n =
      7 * (n / 3) + (n % 3) + 1 + ((n % 3) + 1) / 2 := by
    have h := Nat.nth_count
      (p := fun x : ℕ => ∀ j, P12790524858344690439.f1 j ≠ x) hp_g
    rw [hcount_g] at h
    exact h
  have ha : P12790524858344690439.a n =
      7 * (n / 3) + (n % 3) + 1 + ((n % 3) + 1) / 2 + 2 := by
    simp only [P12790524858344690439.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
    rw [hnth]
  have hRHS : A047327 (n + 1) =
      ((7 * (n / 3) + (n % 3) + 3 + ((n % 3) + 1) / 2 : ℕ) : ℤ) := by
    simp only [A047327, Nat.add_sub_cancel]
    rw [hP n]
  have hnat : (7 * (n / 3) + (n % 3) + 1 + ((n % 3) + 1) / 2) + 2 =
      7 * (n / 3) + (n % 3) + 3 + ((n % 3) + 1) / 2 := by omega
  rw [ha, hRHS]
  exact_mod_cast hnat
