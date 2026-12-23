import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `floor(comp[3*n]+n/4)` -/
theorem A047380.P7627729904616282741.correct : A047380.P7627729904616282741.Spec := by
  intro n
  classical
  have hp_iff : ∀ x : ℕ, (∀ j, P7627729904616282741.f1 j ≠ x) ↔ x % 3 ≠ 0 := by
    intro x
    constructor
    · intro h hm
      apply h (x / 3)
      simp only [P7627729904616282741.f1, SequenceMachineLib.memo_apply]
      omega
    · intro hx j heq
      simp only [P7627729904616282741.f1, SequenceMachineLib.memo_apply] at heq
      omega
  have hcount : ∀ m : ℕ,
      Nat.count (fun x => ∀ j, P7627729904616282741.f1 j ≠ x) m =
        2 * (m / 3) + (m % 3 - 1) := by
    intro m
    induction m with
    | zero => rfl
    | succ m IH =>
      rw [Nat.count_succ, IH]
      by_cases hm : m % 3 ≠ 0
      · have hpm : ∀ j, P7627729904616282741.f1 j ≠ m := (hp_iff m).mpr hm
        rw [if_pos hpm]
        omega
      · have hpm : ¬ ∀ j, P7627729904616282741.f1 j ≠ m :=
          fun hp => hm ((hp_iff m).mp hp)
        rw [if_neg hpm]
        omega
  have hnth : ∀ k : ℕ,
      Nat.nth (fun x => ∀ j, P7627729904616282741.f1 j ≠ x) k =
        3 * (k / 2) + 1 + k % 2 := by
    intro k
    have hdiv3 : (3 * (k / 2) + 1 + k % 2) / 3 = k / 2 := by omega
    have hmod3 : (3 * (k / 2) + 1 + k % 2) % 3 = 1 + k % 2 := by omega
    have hpC : (fun x => ∀ j, P7627729904616282741.f1 j ≠ x)
        (3 * (k / 2) + 1 + k % 2) :=
      (hp_iff _).mpr (by rw [hmod3]; omega)
    have hcountC :
        Nat.count (fun x => ∀ j, P7627729904616282741.f1 j ≠ x)
          (3 * (k / 2) + 1 + k % 2) = k := by
      rw [hcount (3 * (k / 2) + 1 + k % 2), hdiv3, hmod3]
      omega
    have h := Nat.nth_count
      (p := fun x => ∀ j, P7627729904616282741.f1 j ≠ x) hpC
    rw [hcountC] at h
    exact h
  have ha_eq : ∀ k : ℕ, P7627729904616282741.a k =
      (((3 * (k / 2) + 1 + k % 2 + k / 4 : ℕ) : ℤ)) := by
    intro k
    simp only [P7627729904616282741.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
    rw [hnth k, Int.floor_eq_iff]
    have hdecomp : k = 4 * (k / 4) + k % 4 := by omega
    have hdecompQ : (k : ℚ) = 4 * ((k / 4 : ℕ) : ℚ) + ((k % 4 : ℕ) : ℚ) := by
      exact_mod_cast hdecomp
    have hr0 : (0 : ℚ) ≤ ((k % 4 : ℕ) : ℚ) := by exact_mod_cast Nat.zero_le _
    have hr4 : ((k % 4 : ℕ) : ℚ) < 4 := by
      have hr : k % 4 < 4 := by omega
      exact_mod_cast hr
    have hcastR : ((((3 * (k / 2) + 1 + k % 2 + k / 4 : ℕ) : ℤ) : ℚ)) =
        ((3 * (k / 2) + 1 + k % 2 : ℕ) : ℚ) + ((k / 4 : ℕ) : ℚ) := by
      rw [Int.cast_natCast, Nat.cast_add]
    rw [hcastR]
    constructor <;> linarith
  have hA : ∀ k : ℕ, A047380 (k + 1) = P303040601324258645.a k := by
    intro k
    simp [A047380]
  have hR : ∀ k : ℕ, P303040601324258645.a k =
      (((3 * (k / 2) + 1 + k % 2 + k / 4 : ℕ) : ℤ)) := by
    intro k
    refine Nat.strong_induction_on k ?_
    intro k IH
    by_cases hk : k < 5
    · interval_cases k <;>
        norm_num [P303040601324258645.a, SequenceMachineLib.rec_of_lt]
    · have hk5 : 5 ≤ k := by omega
      have hrec : P303040601324258645.a k =
          P303040601324258645.a (k - 1) + P303040601324258645.a (k - 4) -
            P303040601324258645.a (k - 5) := by
        simp only [P303040601324258645.a]
        rw [SequenceMachineLib.rec_of_le ([1, 2, 4, 5, 8] : List ℤ) _ (by simp; omega)]
        dsimp only
        rw [if_pos (show k - 1 < k by omega), if_pos (show k - 4 < k by omega),
          if_pos (show k - 5 < k by omega)]
      rw [hrec, IH (k - 1) (by omega), IH (k - 4) (by omega), IH (k - 5) (by omega)]
      have hnat : (3 * (k / 2) + 1 + k % 2 + k / 4) +
            (3 * ((k - 5) / 2) + 1 + (k - 5) % 2 + (k - 5) / 4) =
          (3 * ((k - 1) / 2) + 1 + (k - 1) % 2 + (k - 1) / 4) +
            (3 * ((k - 4) / 2) + 1 + (k - 4) % 2 + (k - 4) / 4) := by omega
      have hcast : (((3 * (k / 2) + 1 + k % 2 + k / 4 : ℕ) : ℤ)) +
            (((3 * ((k - 5) / 2) + 1 + (k - 5) % 2 + (k - 5) / 4 : ℕ) : ℤ)) =
          (((3 * ((k - 1) / 2) + 1 + (k - 1) % 2 + (k - 1) / 4 : ℕ) : ℤ)) +
            (((3 * ((k - 4) / 2) + 1 + (k - 4) % 2 + (k - 4) / 4 : ℕ) : ℤ)) := by
        exact_mod_cast hnat
      linarith
  rw [ha_eq n, hA n, hR n]
