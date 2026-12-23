import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[2+lcm(5, n)]` -/
theorem A047207.P9961259966123472953.correct : A047207.P9961259966123472953.Spec := by
  classical
  intro n
  have hf : ∀ j, P9961259966123472953.f1 j = 2 + Nat.lcm 5 j := by
    intro j
    simp [P9961259966123472953.f1]
  have hiff : ∀ x : ℕ, (∀ j, P9961259966123472953.f1 j ≠ x) ↔ x % 5 ≠ 2 := by
    intro x
    constructor
    · intro hx hmod
      apply hx (x - 2)
      have h5dvd : 5 ∣ x - 2 := ⟨x / 5, by omega⟩
      have hlcm : Nat.lcm 5 (x - 2) = x - 2 :=
        Nat.dvd_antisymm (Nat.lcm_dvd h5dvd dvd_rfl) (Nat.dvd_lcm_right 5 (x - 2))
      rw [hf (x - 2), hlcm]
      omega
    · intro hx j hj
      rw [hf j] at hj
      obtain ⟨k, hk⟩ := Nat.dvd_lcm_left 5 j
      omega
  have hcount : ∀ m : ℕ, Nat.count (fun x : ℕ => ∀ j, P9961259966123472953.f1 j ≠ x) m = m - (m + 2) / 5 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      by_cases hm : m % 5 = 2
      · have hp : ¬ (∀ j, P9961259966123472953.f1 j ≠ m) :=
          fun h => (hiff m).mp h hm
        rw [if_neg hp]
        omega
      · have hp : ∀ j, P9961259966123472953.f1 j ≠ m := (hiff m).mpr hm
        rw [if_pos hp]
        omega
  have hp_g : ∀ j, P9961259966123472953.f1 j ≠ (n + (n + 2) / 4) :=
    (hiff _).mpr (by omega)
  have hcount_g : Nat.count (fun x : ℕ => ∀ j, P9961259966123472953.f1 j ≠ x) (n + (n + 2) / 4) = n := by
    rw [hcount]
    omega
  have hnth : Nat.nth (fun x : ℕ => ∀ j, P9961259966123472953.f1 j ≠ x) n = n + (n + 2) / 4 := by
    have h := Nat.nth_count (p := fun x : ℕ => ∀ j, P9961259966123472953.f1 j ≠ x) hp_g
    rw [hcount_g] at h
    exact h
  have ha : P9961259966123472953.a n = n + (n + 2) / 4 := by
    simp only [P9961259966123472953.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    rw [hnth]
  have hB : ∀ n, A047207.P5182596554560112218.a n = (((n + (n + 2) / 4) : ℕ) : ℤ) := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n ih
    have hlen : ([0, 1, 3, 4, 5] : List ℤ).length = 5 := rfl
    by_cases hn : n < 5
    · have hrec : A047207.P5182596554560112218.a n =
          ([0, 1, 3, 4, 5] : List ℤ)[n]'(by rw [hlen]; exact hn) :=
        SequenceMachineLib.rec_of_lt _ _ (by rw [hlen]; exact hn)
      interval_cases n <;> simp [hrec]
    · have hn5 : 5 ≤ n := by omega
      have hle : ([0, 1, 3, 4, 5] : List ℤ).length ≤ n := by
        rw [hlen]
        exact hn5
      have hrec : A047207.P5182596554560112218.a n =
          A047207.P5182596554560112218.a (n - 1) +
          A047207.P5182596554560112218.a (n - 4) -
          A047207.P5182596554560112218.a (n - 5) := by
        have h := SequenceMachineLib.rec_of_le ([0, 1, 3, 4, 5] : List ℤ)
          (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) hle
        have h1 : n - 1 < n := by omega
        have h4 : n - 4 < n := by omega
        have h5 : n - 5 < n := by omega
        simp only [if_pos h1, if_pos h4, if_pos h5] at h
        exact h
      rw [hrec, ih (n - 1) (by omega), ih (n - 4) (by omega), ih (n - 5) (by omega)]
      omega
  have hA : A047207 (n + 1) = A047207.P5182596554560112218.a n := rfl
  rw [ha, hA, hB n]
