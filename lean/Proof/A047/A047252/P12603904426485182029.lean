import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[A016933(n)]` -/
theorem A047252.P12603904426485182029.correct : A047252.P12603904426485182029.Spec := by
  intro n
  classical
  have hf1 : ∀ j : ℕ, A047252.P12603904426485182029.f1 j = ((6 * j + 2 : ℕ) : ℤ) := by
    intro j
    simp only [A047252.P12603904426485182029.f1, SequenceMachineLib.memo_apply,
      A016933, A016933.P15647137774340761443.a]
  have hp_iff : ∀ x : ℕ, (∀ j, A047252.P12603904426485182029.f1 j ≠ (x : ℤ)) ↔
      x % 6 ≠ 2 := by
    intro x
    constructor
    · intro h hx
      apply h (x / 6)
      rw [hf1 (x / 6)]
      have h10 : 6 * (x / 6) + 2 = x := by omega
      rw [h10]
    · intro hx j hj
      rw [hf1 j] at hj
      apply hx
      have h10 : 6 * j + 2 = x := by exact_mod_cast hj
      omega
  have hcount : ∀ m : ℕ, Nat.count
      (fun x => ∀ j, A047252.P12603904426485182029.f1 j ≠ (x : ℤ)) m =
      m - (m + 3) / 6 := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Nat.count_succ, ih]
      by_cases hm : m % 6 = 2
      · have hpm : ¬ ∀ j, A047252.P12603904426485182029.f1 j ≠ (m : ℤ) :=
          fun hp => (hp_iff m).mp hp hm
        rw [if_neg hpm]
        omega
      · have hpm : ∀ j, A047252.P12603904426485182029.f1 j ≠ (m : ℤ) :=
          (hp_iff m).mpr hm
        rw [if_pos hpm]
        omega
  have hpC : ∀ j, A047252.P12603904426485182029.f1 j ≠
      ((n + (n + 3) / 5 : ℕ) : ℤ) :=
    (hp_iff _).mpr (by omega)
  have hcountC : Nat.count
      (fun x => ∀ j, A047252.P12603904426485182029.f1 j ≠ (x : ℤ)) (n + (n + 3) / 5) = n := by
    rw [hcount]
    omega
  have hnth : Nat.nth
      (fun x => ∀ j, A047252.P12603904426485182029.f1 j ≠ (x : ℤ)) n = n + (n + 3) / 5 := by
    have h := Nat.nth_count
      (p := fun x => ∀ j, A047252.P12603904426485182029.f1 j ≠ (x : ℤ)) hpC
    rw [hcountC] at h
    exact h
  have ha : A047252.P12603904426485182029.a n = n + (n + 3) / 5 := by
    simp only [A047252.P12603904426485182029.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
    rw [hnth]
  have hrec : ∀ k : ℕ, A047252.P1494296195459283499.a k =
      ((k + (k + 3) / 5 : ℕ) : ℤ) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases hk : k < 6
      · interval_cases k <;>
          simp [A047252.P1494296195459283499.a, SequenceMachineLib.rec_of_lt] <;> norm_num
      · have h6 : 6 ≤ k := by omega
        have hstep : A047252.P1494296195459283499.a k =
            A047252.P1494296195459283499.a (k - 1) +
            A047252.P1494296195459283499.a (k - 5) -
            A047252.P1494296195459283499.a (k - 6) := by
          have ha1 : k - 1 < k := by omega
          have ha5 : k - 5 < k := by omega
          have ha6 : k - 6 < k := by omega
          simp only [A047252.P1494296195459283499.a]
          rw [SequenceMachineLib.rec_of_le ([0, 1, 3, 4, 5, 6] : List ℤ)
            (fun n a => a (n - 1) + a (n - 5) - a (n - 6)) (by simpa using h6)]
          dsimp only
          rw [if_pos ha1, if_pos ha5, if_pos ha6]
        rw [hstep, ih (k - 1) (by omega), ih (k - 5) (by omega), ih (k - 6) (by omega)]
        have hnat : (k - 1 + (k - 1 + 3) / 5) + (k - 5 + (k - 5 + 3) / 5) =
            (k - 6 + (k - 6 + 3) / 5) + (k + (k + 3) / 5) := by omega
        have hcast := congrArg (fun x : ℕ => (x : ℤ)) hnat
        push_cast at hcast
        omega
  rw [ha]
  simp only [A047252, Nat.add_sub_cancel]
  exact (hrec n).symm
