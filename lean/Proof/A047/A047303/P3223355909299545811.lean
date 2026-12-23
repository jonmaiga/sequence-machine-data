import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[7*n-2]` -/
theorem A047303.P3223355909299545811.correct : A047303.P3223355909299545811.Spec := by
  intro n
  classical
  have hp_iff : ∀ x : ℕ, (∀ j, P3223355909299545811.f1 j ≠ (x : ℤ)) ↔ x % 7 ≠ 5 := by
    intro x
    constructor
    · intro h hx
      apply h ((x + 2) / 7)
      have hnat : 7 * ((x + 2) / 7) = x + 2 := by omega
      have h2 : (7 : ℤ) * (((x + 2) / 7 : ℕ) : ℤ) = (x : ℤ) + 2 := by
        exact_mod_cast hnat
      simp only [P3223355909299545811.f1, SequenceMachineLib.memo_apply]
      omega
    · intro hx j hj
      simp only [P3223355909299545811.f1, SequenceMachineLib.memo_apply] at hj
      push_cast at hj
      omega
  have hcount : ∀ m : ℕ,
      Nat.count (fun x : ℕ => ∀ j, P3223355909299545811.f1 j ≠ (x : ℤ)) m =
        m - (m + 1) / 7 := by
    intro m
    induction m with
    | zero => simp
    | succ m IH =>
      rw [Nat.count_succ, IH]
      by_cases hm : m % 7 = 5
      · have hpm : ¬ ∀ j, P3223355909299545811.f1 j ≠ (m : ℤ) :=
          fun hp => (hp_iff m).mp hp hm
        rw [if_neg hpm]
        omega
      · have hpm : ∀ j, P3223355909299545811.f1 j ≠ (m : ℤ) := (hp_iff m).mpr hm
        rw [if_pos hpm]
        omega
  have hc_mod : ∀ k : ℕ, (k + (k + 1) / 6) % 7 ≠ 5 := by
    intro k
    omega
  have hc_count : ∀ k : ℕ,
      Nat.count (fun x : ℕ => ∀ j, P3223355909299545811.f1 j ≠ (x : ℤ))
        (k + (k + 1) / 6) = k := by
    intro k
    rw [hcount]
    omega
  have hnth : ∀ k : ℕ,
      Nat.nth (fun x : ℕ => ∀ j, P3223355909299545811.f1 j ≠ (x : ℤ)) k =
        k + (k + 1) / 6 := by
    intro k
    have hpC : ∀ j, P3223355909299545811.f1 j ≠ ((k + (k + 1) / 6 : ℕ) : ℤ) :=
      (hp_iff _).mpr (hc_mod k)
    have h := Nat.nth_count (p := fun x : ℕ => ∀ j, P3223355909299545811.f1 j ≠ (x : ℤ)) hpC
    rw [hc_count k] at h
    exact h
  have ha_formula : ∀ k : ℕ, P3223355909299545811.a k = k + (k + 1) / 6 := by
    intro k
    simp only [P3223355909299545811.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
    exact hnth k
  have hrec_eq : ∀ k : ℕ, ((k + (k + 1) / 6 : ℕ) : ℤ) =
      A047303.P14416991591289247689.a k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k IH =>
      by_cases hk : k < 7
      · interval_cases k <;>
          norm_num [A047303.P14416991591289247689.a,
            SequenceMachineLib.rec_of_lt]
      · have hk7 : 7 ≤ k := by omega
        have hr : A047303.P14416991591289247689.a k =
            A047303.P14416991591289247689.a (k - 1) +
            A047303.P14416991591289247689.a (k - 6) -
            A047303.P14416991591289247689.a (k - 7) := by
          have h := SequenceMachineLib.rec_of_le ([0, 1, 2, 3, 4, 6, 7] : List ℤ)
            (fun n a => a (n - 1) + a (n - 6) - a (n - 7)) (n := k) (by simpa using hk7)
          simp only [A047303.P14416991591289247689.a]
          rw [h]
          simp [show k - 1 < k by omega, show k - 6 < k by omega,
            show k - 7 < k by omega]
        have h1 := IH (k - 1) (by omega)
        have h6 := IH (k - 6) (by omega)
        have h7 := IH (k - 7) (by omega)
        rw [hr, ← h1, ← h6, ← h7]
        push_cast
        omega
  rw [ha_formula n]
  have hRHS : A047303 (n + 1) =
      A047303.P14416991591289247689.a n := by
    simp [A047303]
  rw [hRHS]
  exact hrec_eq n
