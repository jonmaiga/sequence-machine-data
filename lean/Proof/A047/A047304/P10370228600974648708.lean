import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[7*gcd(n, n)]` -/
theorem A047304.P10370228600974648708.correct : A047304.P10370228600974648708.Spec := by
  intro n
  classical
  have hgcd : ∀ j : ℕ, Nat.gcd j j = j := by
    intro j
    exact Nat.dvd_antisymm (Nat.gcd_dvd_left j j)
      (Nat.dvd_gcd (dvd_refl j) (dvd_refl j))
  have hf1 : ∀ j : ℕ, P10370228600974648708.f1 j = 7 * j := by
    intro j
    simp only [P10370228600974648708.f1, SequenceMachineLib.memo_apply]
    rw [hgcd j]
  have hp_iff : ∀ x : ℕ, (∀ j, P10370228600974648708.f1 j ≠ x) ↔
      x % 7 ≠ 0 := by
    intro x
    constructor
    · intro h
      by_cases hx : x % 7 = 0
      · exfalso
        apply h (x / 7)
        rw [hf1 (x / 7)]
        omega
      · exact hx
    · intro hx j hj
      rw [hf1 j] at hj
      omega
  have ha_eq : ∀ k : ℕ, P10370228600974648708.a k =
      Nat.nth (fun x => ∀ j, P10370228600974648708.f1 j ≠ x) k := by
    intro k
    simp only [P10370228600974648708.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
  have hcount : ∀ m : ℕ,
      Nat.count (fun x => ∀ j, P10370228600974648708.f1 j ≠ x) m =
        6 * (m / 7) + (m % 7 - 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m IH =>
      rw [Nat.count_succ, IH]
      by_cases hm : m % 7 = 0
      · have hpm : ¬ ∀ j, P10370228600974648708.f1 j ≠ m := by
          intro hp
          have hh := (hp_iff m).mp hp
          omega
        rw [if_neg hpm]
        omega
      · have hpm : ∀ j, P10370228600974648708.f1 j ≠ m :=
          (hp_iff m).mpr hm
        rw [if_pos hpm]
        omega
  have hr6 : n % 6 < 6 := Nat.mod_lt _ (by norm_num)
  have hpV : ∀ j, P10370228600974648708.f1 j ≠ n + 1 + n / 6 := by
    apply (hp_iff _).mpr
    omega
  have hcountV : Nat.count (fun x => ∀ j, P10370228600974648708.f1 j ≠ x)
      (n + 1 + n / 6) = n := by
    rw [hcount]
    omega
  have hnth : Nat.nth (fun x => ∀ j, P10370228600974648708.f1 j ≠ x) n =
      n + 1 + n / 6 := by
    have h := Nat.nth_count (p := fun x => ∀ j, P10370228600974648708.f1 j ≠ x) hpV
    rw [hcountV] at h
    exact h
  have hfloor : ⌊(n + 6 : ℚ) / 6⌋ = ((n / 6 : ℕ) : ℤ) + 1 := by
    set q := n / 6 with hqdef
    set r := n % 6 with hrdef
    have hdecomp : n = 6 * q + r := by omega
    have hdecompQ : (n : ℚ) = 6 * (q : ℚ) + (r : ℚ) := by
      exact_mod_cast hdecomp
    have hr6N : r < 6 := by omega
    have hr6Q : (r : ℚ) < 6 := by exact_mod_cast hr6N
    have hr0 : (0 : ℚ) ≤ (r : ℚ) := by exact_mod_cast Nat.zero_le r
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  rw [ha_eq n, hnth]
  show ((n + 1 + n / 6 : ℕ) : ℤ) = (n : ℤ) + ⌊(n + 6 : ℚ) / 6⌋
  rw [hfloor]
  push_cast
  ring
