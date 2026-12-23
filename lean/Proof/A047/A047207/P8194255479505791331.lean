import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[5*xor(1, n)+2]` -/
theorem A047207.P8194255479505791331.correct : A047207.P8194255479505791331.Spec := by
  classical
  intro n
  have hf : ∀ j, P8194255479505791331.f1 j = 5 * Nat.xor 1 j + 2 := by
    intro j
    simp [P8194255479505791331.f1]
  have hxor : ∀ t : ℕ, Nat.xor 1 (Nat.xor 1 t) = t := by
    intro t
    have he : ∀ a b : ℕ, Nat.xor a b = (a ^^^ b) := fun a b => rfl
    rw [he 1 (Nat.xor 1 t), he 1 t, ← Nat.xor_assoc]
    simp
  have hiff : ∀ x : ℕ, (∀ j, P8194255479505791331.f1 j ≠ x) ↔ x % 5 ≠ 2 := by
    intro x
    constructor
    · intro hx hmod
      apply hx (Nat.xor 1 (x / 5))
      rw [hf (Nat.xor 1 (x / 5)), hxor (x / 5)]
      omega
    · intro hx j hj
      rw [hf j] at hj
      exact hx (by omega)
  have hcount : ∀ m : ℕ, Nat.count (fun x : ℕ => ∀ j, P8194255479505791331.f1 j ≠ x) m = m - (m + 2) / 5 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      by_cases hm : m % 5 = 2
      · have hp : ¬ (∀ j, P8194255479505791331.f1 j ≠ m) := fun h => (hiff m).mp h hm
        rw [if_neg hp]
        omega
      · have hp : ∀ j, P8194255479505791331.f1 j ≠ m := (hiff m).mpr hm
        rw [if_pos hp]
        omega
  have hp_g : ∀ j, P8194255479505791331.f1 j ≠ (n + (n + 2) / 4) := (hiff _).mpr (by omega)
  have hcount_g : Nat.count (fun x : ℕ => ∀ j, P8194255479505791331.f1 j ≠ x) (n + (n + 2) / 4) = n := by
    rw [hcount]
    omega
  have hnth : Nat.nth (fun x : ℕ => ∀ j, P8194255479505791331.f1 j ≠ x) n = n + (n + 2) / 4 := by
    have h := Nat.nth_count (p := fun x : ℕ => ∀ j, P8194255479505791331.f1 j ≠ x) hp_g
    rw [hcount_g] at h
    exact h
  have ha : P8194255479505791331.a n = n + (n + 2) / 4 := by
    simp only [P8194255479505791331.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    exact hnth
  have hb : ∀ k : ℕ, A047207.P5182596554560112218.a k = ((k + (k + 2) / 4 : ℕ) : ℤ) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 5
      · have hseed := SequenceMachineLib.rec_of_lt ([0, 1, 3, 4, 5] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := k) (by simpa using hk)
        interval_cases k <;> norm_num [A047207.P5182596554560112218.a, hseed]
      · have hk5 : 5 ≤ k := by omega
        have hrec : A047207.P5182596554560112218.a k = A047207.P5182596554560112218.a (k - 1) + A047207.P5182596554560112218.a (k - 4) - A047207.P5182596554560112218.a (k - 5) := by
          have h := SequenceMachineLib.rec_of_le ([0, 1, 3, 4, 5] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := k) (by simpa using hk5)
          simp only [A047207.P5182596554560112218.a]
          rw [h]
          simp [show k - 1 < k by omega, show k - 4 < k by omega, show k - 5 < k by omega]
        have ih1 := ih (k - 1) (by omega)
        have ih4 := ih (k - 4) (by omega)
        have ih5 := ih (k - 5) (by omega)
        rw [hrec, ih1, ih4, ih5]
        have hnat : (k + (k + 2) / 4) + ((k - 5) + ((k - 5) + 2) / 4) = ((k - 1) + ((k - 1) + 2) / 4) + ((k - 4) + ((k - 4) + 2) / 4) := by omega
        have hcast : (((k + (k + 2) / 4 : ℕ) : ℤ)) + ((((k - 5) + ((k - 5) + 2) / 4 : ℕ) : ℤ)) = ((((k - 1) + ((k - 1) + 2) / 4 : ℕ) : ℤ)) + ((((k - 4) + ((k - 4) + 2) / 4 : ℕ) : ℤ)) := by exact_mod_cast hnat
        linarith
  have hRHS : A047207 (n + 1) = ((n + (n + 2) / 4 : ℕ) : ℤ) := by
    have hbn := hb n
    simpa [A047207] using hbn
  rw [ha, hRHS]
