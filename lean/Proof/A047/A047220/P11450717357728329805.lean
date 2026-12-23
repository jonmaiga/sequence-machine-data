import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[comp[lcm(3, n)]+n+1]` -/
theorem A047220.P11450717357728329805.correct : A047220.P11450717357728329805.Spec := by
  classical
  intro n
  have hf2 : ∀ j, P11450717357728329805.f2 j = Nat.lcm 3 j := by
    intro j
    simp [P11450717357728329805.f2]
  have hiff2 : ∀ x : ℕ, (∀ j, P11450717357728329805.f2 j ≠ x) ↔ x % 3 ≠ 0 := by
    intro x
    constructor
    · intro hx hmod
      apply hx x
      rw [hf2 x]
      have h3dvd : 3 ∣ x := ⟨x / 3, by omega⟩
      exact Nat.dvd_antisymm (Nat.lcm_dvd h3dvd dvd_rfl) (Nat.dvd_lcm_right 3 x)
    · intro hx j hj
      rw [hf2 j] at hj
      have hdvd : 3 ∣ x := by
        rw [← hj]
        exact Nat.dvd_lcm_left 3 j
      obtain ⟨k, hk⟩ := hdvd
      omega
  have hcount2 : ∀ m : ℕ,
      Nat.count (fun x : ℕ => ∀ j, P11450717357728329805.f2 j ≠ x) m = m - (m + 2) / 3 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      by_cases hm : m % 3 = 0
      · have hp : ¬ (∀ j, P11450717357728329805.f2 j ≠ m) :=
          fun h => (hiff2 m).mp h hm
        rw [if_neg hp]
        omega
      · have hp : ∀ j, P11450717357728329805.f2 j ≠ m := (hiff2 m).mpr hm
        rw [if_pos hp]
        omega
  have hg : ∀ k : ℕ,
      Nat.nth (fun x : ℕ => ∀ j, P11450717357728329805.f2 j ≠ x) k = k + 1 + k / 2 := by
    intro k
    have hp_g : ∀ j, P11450717357728329805.f2 j ≠ (k + 1 + k / 2) :=
      (hiff2 _).mpr (by omega)
    have hcount_g :
        Nat.count (fun x : ℕ => ∀ j, P11450717357728329805.f2 j ≠ x) (k + 1 + k / 2) = k := by
      rw [hcount2]
      omega
    have h := Nat.nth_count (p := fun x : ℕ => ∀ j, P11450717357728329805.f2 j ≠ x) hp_g
    rw [hcount_g] at h
    exact h
  have hf1 : ∀ j, P11450717357728329805.f1 j = 2 * j + 2 + j / 2 := by
    intro j
    simp only [P11450717357728329805.f1, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    rw [hg j]
    ring
  have hiff1 : ∀ x : ℕ, (∀ j, P11450717357728329805.f1 j ≠ x) ↔
      (x % 5 = 0 ∨ x % 5 = 1 ∨ x % 5 = 3) := by
    intro x
    constructor
    · intro hx
      by_cases h2 : x % 5 = 2
      · exfalso
        apply hx (2 * (x / 5))
        rw [hf1 (2 * (x / 5))]
        omega
      by_cases h4 : x % 5 = 4
      · exfalso
        apply hx (2 * (x / 5) + 1)
        rw [hf1 (2 * (x / 5) + 1)]
        omega
      · have hlt : x % 5 < 5 := Nat.mod_lt x (by norm_num)
        omega
    · intro hx j hj
      rw [hf1 j] at hj
      rcases hx with h | h | h <;> omega
  have hcount1 : ∀ m : ℕ,
      Nat.count (fun x : ℕ => ∀ j, P11450717357728329805.f1 j ≠ x) m =
        m - 2 * (m / 5) - (m % 5) / 3 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      by_cases hm : (m % 5 = 0 ∨ m % 5 = 1 ∨ m % 5 = 3)
      · have hp : ∀ j, P11450717357728329805.f1 j ≠ m := (hiff1 m).mpr hm
        rw [if_pos hp]
        omega
      · have hp : ¬ (∀ j, P11450717357728329805.f1 j ≠ m) :=
          fun h => hm ((hiff1 m).mp h)
        rw [if_neg hp]
        omega
  have hp_a : ∀ j, P11450717357728329805.f1 j ≠ (n + 2 * (n / 3) + (n % 3) / 2) := by
    apply (hiff1 _).mpr
    have hcases : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases hcases with h | h | h
    · left
      omega
    · right
      left
      omega
    · right
      right
      omega
  have hcount_a :
      Nat.count (fun x : ℕ => ∀ j, P11450717357728329805.f1 j ≠ x)
        (n + 2 * (n / 3) + (n % 3) / 2) = n := by
    rw [hcount1]
    omega
  have hnth1 :
      Nat.nth (fun x : ℕ => ∀ j, P11450717357728329805.f1 j ≠ x) n =
        n + 2 * (n / 3) + (n % 3) / 2 := by
    have h := Nat.nth_count (p := fun x : ℕ => ∀ j, P11450717357728329805.f1 j ≠ x) hp_a
    rw [hcount_a] at h
    exact h
  have ha : P11450717357728329805.a n = n + 2 * (n / 3) + (n % 3) / 2 := by
    simp only [P11450717357728329805.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    rw [hnth1]
  have hs0 : P4379332822883347461.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 3, 5] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by norm_num)
    exact h
  have hs1 : P4379332822883347461.a 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 3, 5] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by norm_num)
    exact h
  have hs2 : P4379332822883347461.a 2 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 3, 5] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by norm_num)
    exact h
  have hs3 : P4379332822883347461.a 3 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 3, 5] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by norm_num)
    exact h
  have key : ∀ n, P4379332822883347461.a n =
      ((n + 2 * (n / 3) + (n % 3) / 2 : ℕ) : ℤ) := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n ih
    by_cases hn : n < 4
    · interval_cases n <;> norm_num [hs0, hs1, hs2, hs3]
    · have hn4 : 4 ≤ n := by omega
      have hrec : P4379332822883347461.a n =
          P4379332822883347461.a (n - 1) + P4379332822883347461.a (n - 3) -
            P4379332822883347461.a (n - 4) := by
        have h1 : n - 1 < n := by omega
        have h3 : n - 3 < n := by omega
        have h4 : n - 4 < n := by omega
        have h := SequenceMachineLib.rec_of_le ([0, 1, 3, 5] : List ℤ)
          (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := n) (by simpa using hn4)
        have h2 : SequenceMachineLib.rec ([0, 1, 3, 5] : List ℤ)
            (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) n =
            SequenceMachineLib.rec ([0, 1, 3, 5] : List ℤ)
              (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n - 1) +
            SequenceMachineLib.rec ([0, 1, 3, 5] : List ℤ)
              (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n - 3) -
            SequenceMachineLib.rec ([0, 1, 3, 5] : List ℤ)
              (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n - 4) := by
          simpa [h1, h3, h4] using h
        exact h2
      rw [hrec, ih (n - 1) (by omega), ih (n - 3) (by omega), ih (n - 4) (by omega)]
      omega
  rw [ha]
  have hA : A047220 (n + 1) = P4379332822883347461.a n := by
    simp [A047220]
  rw [hA]
  exact (key n).symm
