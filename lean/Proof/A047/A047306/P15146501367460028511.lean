import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[A017017(n)-2]` -/
theorem A047306.P15146501367460028511.correct : A047306.P15146501367460028511.Spec := by
  intro n
  classical
  have hf : ∀ j : ℕ, A047306.P15146501367460028511.f1 j = 7 * (j : ℤ) + 1 := by
    intro j
    simp only [A047306.P15146501367460028511.f1, SequenceMachineLib.memo_apply,
      A017017, A017017.P16632027915442464889.a]
    push_cast
    ring
  have hp_iff : ∀ x : ℕ,
      (∀ j : ℕ, A047306.P15146501367460028511.f1 j ≠ (x : ℤ)) ↔ x % 7 ≠ 1 := by
    intro x
    constructor
    · intro h hx
      obtain ⟨j, hj⟩ : ∃ j : ℕ, x = 7 * j + 1 := ⟨x / 7, by omega⟩
      exact h j (by simp [hf j, hj])
    · intro h j hj
      apply h
      have hxz : (x : ℤ) = 7 * (j : ℤ) + 1 := by
        rw [← hf j]
        exact hj.symm
      have hx : x = 7 * j + 1 := by exact_mod_cast hxz
      omega
  have hcount : ∀ m : ℕ,
      Nat.count (fun x : ℕ => ∀ j : ℕ,
        A047306.P15146501367460028511.f1 j ≠ (x : ℤ)) m = m - (m + 5) / 7 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        rw [Nat.count_succ, ih]
        split_ifs with h
        · have hm : m % 7 ≠ 1 := (hp_iff m).mp h
          omega
        · have hm : m % 7 = 1 := by
            by_contra hc
            exact h ((hp_iff m).mpr hc)
          omega
  have hpb : (fun x : ℕ => ∀ j : ℕ,
      A047306.P15146501367460028511.f1 j ≠ (x : ℤ)) (n + (n + 5) / 6) :=
    (hp_iff _).mpr (by omega)
  have hcountb : Nat.count (fun x : ℕ => ∀ j : ℕ,
      A047306.P15146501367460028511.f1 j ≠ (x : ℤ)) (n + (n + 5) / 6) = n := by
    rw [hcount]
    omega
  have hnth : Nat.nth (fun x : ℕ => ∀ j : ℕ,
      A047306.P15146501367460028511.f1 j ≠ (x : ℤ)) n = n + (n + 5) / 6 := by
    conv_lhs => rw [← hcountb]
    apply Nat.nth_count
    exact hpb
  have ha : A047306.P15146501367460028511.a n = n + (n + 5) / 6 := by
    simp only [A047306.P15146501367460028511.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
    exact hnth
  have hfloor : ⌊((n : ℚ) - 1) / 6⌋ = (((n + 5) / 6 : ℕ) : ℤ) - 1 := by
    set q := (n + 5) / 6 with hqdef
    set r := (n + 5) % 6 with hrdef
    have hnat : 6 * q + r = n + 5 := by omega
    have hqeq : (n : ℚ) + 5 = 6 * (q : ℚ) + (r : ℚ) := by
      exact_mod_cast hnat.symm
    have hrlt : r < 6 := by omega
    have hrnn : (0 : ℚ) ≤ (r : ℚ) := by exact_mod_cast Nat.zero_le r
    have hrltq : (r : ℚ) < 6 := by exact_mod_cast hrlt
    rw [Int.floor_eq_iff]
    constructor
    · push_cast
      linarith
    · push_cast
      linarith
  rw [ha]
  simp only [A047306, A047306.P11163622498851156011.a,
    SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  push_cast
  rw [hfloor]
  push_cast
  omega
