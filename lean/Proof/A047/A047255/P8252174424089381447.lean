import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[and(1, n)+3*n]` -/
theorem A047255.P8252174424089381447.correct : A047255.P8252174424089381447.Spec := by
  classical
  have hf : ∀ j, P8252174424089381447.f1 j = 3 * j + j % 2 := by
    intro j
    simp only [P8252174424089381447.f1, SequenceMachineLib.memo_apply]
    have hland : Nat.land 1 j = j % 2 := by
      first
        | omega
        | simp
    rw [hland]
    ring
  have hiff : ∀ x : ℕ, (∀ j, P8252174424089381447.f1 j ≠ x) ↔ x % 6 ≠ 0 ∧ x % 6 ≠ 4 := by
    intro x
    constructor
    · intro hx
      constructor
      · intro hx0
        apply hx (2 * (x / 6))
        rw [hf]
        omega
      · intro hx4
        apply hx (2 * (x / 6) + 1)
        rw [hf]
        omega
    · intro hx j hj
      obtain ⟨hx0, hx4⟩ := hx
      rw [hf j] at hj
      omega
  have hcount : ∀ m : ℕ, Nat.count (fun x : ℕ => ∀ j, P8252174424089381447.f1 j ≠ x) m = m - (m + 5) / 6 - (m + 1) / 6 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      have hm6 : m % 6 = 0 ∨ m % 6 = 1 ∨ m % 6 = 2 ∨ m % 6 = 3 ∨ m % 6 = 4 ∨ m % 6 = 5 := by
        have hlt : m % 6 < 6 := Nat.mod_lt m (by norm_num)
        omega
      rcases hm6 with hm | hm | hm | hm | hm | hm
      · have hp : ¬ ∀ j, P8252174424089381447.f1 j ≠ m := fun h => ((hiff m).mp h).1 hm
        rw [if_neg hp]
        omega
      · have hp : ∀ j, P8252174424089381447.f1 j ≠ m := (hiff m).mpr ⟨by omega, by omega⟩
        rw [if_pos hp]
        omega
      · have hp : ∀ j, P8252174424089381447.f1 j ≠ m := (hiff m).mpr ⟨by omega, by omega⟩
        rw [if_pos hp]
        omega
      · have hp : ∀ j, P8252174424089381447.f1 j ≠ m := (hiff m).mpr ⟨by omega, by omega⟩
        rw [if_pos hp]
        omega
      · have hp : ¬ ∀ j, P8252174424089381447.f1 j ≠ m := fun h => ((hiff m).mp h).2 hm
        rw [if_neg hp]
        omega
      · have hp : ∀ j, P8252174424089381447.f1 j ≠ m := (hiff m).mpr ⟨by omega, by omega⟩
        rw [if_pos hp]
        omega
  have haux : ∀ k : ℕ, A047255.P1071511240433996966.a k = 6 * (k / 4) + (if k % 4 = 0 then 1 else if k % 4 = 1 then 2 else if k % 4 = 2 then 3 else 5) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 4
      · have hkcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
        rcases hkcases with rfl | rfl | rfl | rfl
        · simp only [A047255.P1071511240433996966.a]
          rw [SequenceMachineLib.rec_of_lt _ _ (by decide)]; decide
        · simp only [A047255.P1071511240433996966.a]
          rw [SequenceMachineLib.rec_of_lt _ _ (by decide)]; decide
        · simp only [A047255.P1071511240433996966.a]
          rw [SequenceMachineLib.rec_of_lt _ _ (by decide)]; decide
        · simp only [A047255.P1071511240433996966.a]
          rw [SequenceMachineLib.rec_of_lt _ _ (by decide)]; decide
      · have hk4 : 4 ≤ k := by omega
        have ih' := ih (k - 4) (by omega)
        have hrec : A047255.P1071511240433996966.a k = A047255.P1071511240433996966.a (k - 4) + 6 := by
          simp only [A047255.P1071511240433996966.a]
          rw [SequenceMachineLib.rec_of_le _ _ (by simp; omega)]
          dsimp only
          rw [if_pos (show k - 4 < k by omega)]
        rw [hrec, ih']
        have hdiv : k / 4 = (k - 4) / 4 + 1 := by omega
        have hmod : k % 4 = (k - 4) % 4 := by omega
        rw [hdiv, hmod]
        ring
  intro n
  have hr : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by
    have hlt : n % 4 < 4 := Nat.mod_lt n (by norm_num)
    omega
  have hp_cand : ∀ j, P8252174424089381447.f1 j ≠ 6 * (n / 4) + (if n % 4 = 0 then 1 else if n % 4 = 1 then 2 else if n % 4 = 2 then 3 else 5) := by
    apply (hiff _).mpr
    constructor
    · rcases hr with hm | hm | hm | hm <;> simp [hm] <;> omega
    · rcases hr with hm | hm | hm | hm <;> simp [hm] <;> omega
  have hcount_cand : Nat.count (fun x : ℕ => ∀ j, P8252174424089381447.f1 j ≠ x) (6 * (n / 4) + (if n % 4 = 0 then 1 else if n % 4 = 1 then 2 else if n % 4 = 2 then 3 else 5)) = n := by
    rw [hcount]
    rcases hr with hm | hm | hm | hm <;> simp [hm] <;> omega
  have hnth : Nat.nth (fun x : ℕ => ∀ j, P8252174424089381447.f1 j ≠ x) n = 6 * (n / 4) + (if n % 4 = 0 then 1 else if n % 4 = 1 then 2 else if n % 4 = 2 then 3 else 5) := by
    have h := Nat.nth_count (p := fun x : ℕ => ∀ j, P8252174424089381447.f1 j ≠ x) hp_cand
    rw [hcount_cand] at h
    exact h
  have ha : P8252174424089381447.a n = 6 * (n / 4) + (if n % 4 = 0 then 1 else if n % 4 = 1 then 2 else if n % 4 = 2 then 3 else 5) := by
    simp only [P8252174424089381447.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    exact hnth
  have hRHS : A047255 (n + 1) = (((6 * (n / 4) + (if n % 4 = 0 then 1 else if n % 4 = 1 then 2 else if n % 4 = 2 then 3 else 5)) : ℕ) : ℤ) := by
    simp only [A047255]
    rw [show n + 1 - 1 = n by omega, haux n]
  rw [ha, hRHS]
