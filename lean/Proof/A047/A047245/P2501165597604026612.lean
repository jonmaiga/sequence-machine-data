import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[2*n-(n+1)%3]` -/
theorem A047245.P2501165597604026612.correct : A047245.P2501165597604026612.Spec := by
  intro n
  classical
  have hf1 : ∀ j : ℕ, P2501165597604026612.f1 j =
      (2 * j : ℤ) - (((j + 1) % 3 : ℕ) : ℤ) := by
    intro j
    simp only [P2501165597604026612.f1, SequenceMachineLib.memo_apply]
  have hp_iff : ∀ x : ℕ, (∀ j, P2501165597604026612.f1 j ≠ (x : ℤ)) ↔
      (x % 6 = 1 ∨ x % 6 = 2 ∨ x % 6 = 3) := by
    intro x
    constructor
    · intro h
      have hx6 : x % 6 < 6 := Nat.mod_lt _ (by norm_num)
      have h0 : x % 6 ≠ 0 := by
        intro hx0
        apply h (3 * (x / 6) + 1)
        rw [hf1]
        have hmod : (3 * (x / 6) + 1 + 1) % 3 = 2 := by omega
        rw [hmod]
        have hxeq : x = 6 * (x / 6) := by omega
        have hxint : (x : ℤ) = 6 * ((x / 6 : ℕ) : ℤ) := by exact_mod_cast hxeq
        push_cast
        linarith [hxint]
      have h4 : x % 6 ≠ 4 := by
        intro hx4
        apply h (3 * (x / 6) + 2)
        rw [hf1]
        have hmod : (3 * (x / 6) + 2 + 1) % 3 = 0 := by omega
        rw [hmod]
        have hxeq : x = 6 * (x / 6) + 4 := by omega
        have hxint : (x : ℤ) = 6 * ((x / 6 : ℕ) : ℤ) + 4 := by exact_mod_cast hxeq
        push_cast
        linarith [hxint]
      have h5 : x % 6 ≠ 5 := by
        intro hx5
        apply h (3 * (x / 6) + 3)
        rw [hf1]
        have hmod : (3 * (x / 6) + 3 + 1) % 3 = 1 := by omega
        rw [hmod]
        have hxeq : x = 6 * (x / 6) + 5 := by omega
        have hxint : (x : ℤ) = 6 * ((x / 6 : ℕ) : ℤ) + 5 := by exact_mod_cast hxeq
        push_cast
        linarith [hxint]
      omega
    · intro hx j hj
      rw [hf1 j] at hj
      push_cast at hj
      omega
  have ha_eq : ∀ k : ℕ, P2501165597604026612.a k =
      Nat.nth (fun x => ∀ j, P2501165597604026612.f1 j ≠ (x : ℤ)) k := by
    intro k
    simp only [P2501165597604026612.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
  have hcount : ∀ m : ℕ,
      Nat.count (fun x => ∀ j, P2501165597604026612.f1 j ≠ (x : ℤ)) m =
        3 * (m / 6) + Nat.min (m % 6 - 1) 3 := by
    intro m
    induction m with
    | zero => simp
    | succ m IH =>
      rw [Nat.count_succ, IH]
      have hr_cases : m % 6 = 0 ∨ m % 6 = 1 ∨ m % 6 = 2 ∨ m % 6 = 3 ∨
          m % 6 = 4 ∨ m % 6 = 5 := by
        have hlt : m % 6 < 6 := Nat.mod_lt _ (by norm_num)
        omega
      rcases hr_cases with hr | hr | hr | hr | hr | hr
      · have hpm : ¬ ∀ j, P2501165597604026612.f1 j ≠ (m : ℤ) := by
          intro hp
          have hc := (hp_iff m).mp hp
          omega
        rw [if_neg hpm]
        have hdiv : (m + 1) / 6 = m / 6 := by omega
        have hmod : (m + 1) % 6 = 1 := by omega
        rw [hdiv, hmod, hr]
        rfl
      · have hpm : ∀ j, P2501165597604026612.f1 j ≠ (m : ℤ) :=
          (hp_iff m).mpr (by omega)
        rw [if_pos hpm]
        have hdiv : (m + 1) / 6 = m / 6 := by omega
        have hmod : (m + 1) % 6 = 2 := by omega
        rw [hdiv, hmod, hr]
        rfl
      · have hpm : ∀ j, P2501165597604026612.f1 j ≠ (m : ℤ) :=
          (hp_iff m).mpr (by omega)
        rw [if_pos hpm]
        have hdiv : (m + 1) / 6 = m / 6 := by omega
        have hmod : (m + 1) % 6 = 3 := by omega
        rw [hdiv, hmod, hr]
        rfl
      · have hpm : ∀ j, P2501165597604026612.f1 j ≠ (m : ℤ) :=
          (hp_iff m).mpr (by omega)
        rw [if_pos hpm]
        have hdiv : (m + 1) / 6 = m / 6 := by omega
        have hmod : (m + 1) % 6 = 4 := by omega
        rw [hdiv, hmod, hr]
        rfl
      · have hpm : ¬ ∀ j, P2501165597604026612.f1 j ≠ (m : ℤ) := by
          intro hp
          have hc := (hp_iff m).mp hp
          omega
        rw [if_neg hpm]
        have hdiv : (m + 1) / 6 = m / 6 := by omega
        have hmod : (m + 1) % 6 = 5 := by omega
        rw [hdiv, hmod, hr]
        rfl
      · have hpm : ¬ ∀ j, P2501165597604026612.f1 j ≠ (m : ℤ) := by
          intro hp
          have hc := (hp_iff m).mp hp
          omega
        rw [if_neg hpm]
        have hdiv : (m + 1) / 6 = m / 6 + 1 := by omega
        have hmod : (m + 1) % 6 = 0 := by omega
        rw [hdiv, hmod, hr]
        rfl
  have hCdiv : (n + 1 + 3 * (n / 3)) / 6 = n / 3 := by omega
  have hCmod : (n + 1 + 3 * (n / 3)) % 6 = n % 3 + 1 := by omega
  have hpC : ∀ j, P2501165597604026612.f1 j ≠ ((n + 1 + 3 * (n / 3) : ℕ) : ℤ) :=
    (hp_iff _).mpr (by rw [hCmod]; omega)
  have hcountC : Nat.count (fun x => ∀ j, P2501165597604026612.f1 j ≠ (x : ℤ))
      (n + 1 + 3 * (n / 3)) = n := by
    rw [hcount, hCdiv, hCmod]
    have hmin : Nat.min (n % 3 + 1 - 1) 3 = n % 3 := by
      have hlt : n % 3 < 3 := Nat.mod_lt _ (by norm_num)
      have h1 : n % 3 + 1 - 1 = n % 3 := Nat.add_sub_cancel _ _
      rw [h1]
      exact Nat.min_eq_left (le_of_lt hlt)
    rw [hmin]
    omega
  have hnth : Nat.nth (fun x => ∀ j, P2501165597604026612.f1 j ≠ (x : ℤ)) n =
      n + 1 + 3 * (n / 3) := by
    have h := Nat.nth_count (p := fun x => ∀ j, P2501165597604026612.f1 j ≠ (x : ℤ)) hpC
    rw [hcountC] at h
    exact h
  have hfloor : ⌊((n : ℚ) / 3)⌋ = ((n / 3 : ℕ) : ℤ) := by
    set q := n / 3 with hqdef
    set r := n % 3 with hrdef
    have hdecomp : n = 3 * q + r := by omega
    have hdecompQ : (n : ℚ) = 3 * (q : ℚ) + (r : ℚ) := by
      exact_mod_cast hdecomp
    have hr3N : r < 3 := by omega
    have hr3 : (r : ℚ) < 3 := by exact_mod_cast hr3N
    have hr0 : (0 : ℚ) ≤ (r : ℚ) := by exact_mod_cast Nat.zero_le r
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  rw [ha_eq n, hnth]
  show (((n + 1 + 3 * (n / 3) : ℕ) : ℤ)) = 3 * ⌊((n : ℚ) / 3)⌋ + ((n : ℤ) + 1)
  rw [hfloor]
  push_cast
  ring
