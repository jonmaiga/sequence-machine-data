import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[(2*n)%3+2*n]` -/
theorem A047245.P9920091034206305785.correct : A047245.P9920091034206305785.Spec := by
  intro n
  classical
  have hf1 : ∀ j : ℕ, P9920091034206305785.f1 j = 2 * j % 3 + 2 * j := by
    intro j
    simp only [P9920091034206305785.f1, SequenceMachineLib.memo_apply]
  have hp_iff : ∀ x : ℕ,
      (∀ j, P9920091034206305785.f1 j ≠ x) ↔
        x % 6 = 1 ∨ x % 6 = 2 ∨ x % 6 = 3 := by
    intro x
    constructor
    · intro h
      have hx6 : x % 6 = 0 ∨ x % 6 = 1 ∨ x % 6 = 2 ∨
          x % 6 = 3 ∨ x % 6 = 4 ∨ x % 6 = 5 := by omega
      rcases hx6 with h0 | h1 | h2 | h3 | h4 | h5
      · exfalso
        apply h (3 * (x / 6))
        rw [hf1 (3 * (x / 6))]
        omega
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3)
      · exfalso
        apply h (3 * (x / 6) + 1)
        rw [hf1 (3 * (x / 6) + 1)]
        omega
      · exfalso
        apply h (3 * (x / 6) + 2)
        rw [hf1 (3 * (x / 6) + 2)]
        omega
    · intro hx j hj
      rw [hf1 j] at hj
      omega
  have ha_eq : ∀ k : ℕ, P9920091034206305785.a k =
      Nat.nth (fun x => ∀ j, P9920091034206305785.f1 j ≠ x) k := by
    intro k
    simp only [P9920091034206305785.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
  have hcount : ∀ m : ℕ,
      Nat.count (fun x => ∀ j, P9920091034206305785.f1 j ≠ x) m =
        3 * (m / 6) + ((m % 6 - 1) - (m % 6 - 4)) := by
    intro m
    induction m with
    | zero => simp
    | succ m IH =>
      rw [Nat.count_succ, IH]
      by_cases hpm : ∀ j, P9920091034206305785.f1 j ≠ m
      · rw [if_pos hpm]
        have hm : m % 6 = 1 ∨ m % 6 = 2 ∨ m % 6 = 3 := (hp_iff m).mp hpm
        omega
      · rw [if_neg hpm]
        have hm : m % 6 = 0 ∨ m % 6 = 4 ∨ m % 6 = 5 := by
          have hlt : m % 6 < 6 := Nat.mod_lt _ (by norm_num)
          have hnot : ¬ (m % 6 = 1 ∨ m % 6 = 2 ∨ m % 6 = 3) := by
            intro hm'
            exact hpm ((hp_iff m).mpr hm')
          omega
        omega
  have hpC : ∀ j, P9920091034206305785.f1 j ≠ n + 1 + 3 * (n / 3) := by
    apply (hp_iff _).mpr
    rcases (show n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 by omega) with h | h | h
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (by omega))
  have hcountC : Nat.count (fun x => ∀ j, P9920091034206305785.f1 j ≠ x)
      (n + 1 + 3 * (n / 3)) = n := by
    rw [hcount]
    rcases (show n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 by omega) with h | h | h <;> omega
  have hnth : Nat.nth (fun x => ∀ j, P9920091034206305785.f1 j ≠ x) n =
      n + 1 + 3 * (n / 3) := by
    have h := Nat.nth_count (p := fun x => ∀ j, P9920091034206305785.f1 j ≠ x) hpC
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
  show ((n + 1 + 3 * (n / 3) : ℕ) : ℤ) = 3 * ⌊(n : ℚ) / 3⌋ + (n + 1 : ℤ)
  rw [hfloor]
  push_cast
  ring
