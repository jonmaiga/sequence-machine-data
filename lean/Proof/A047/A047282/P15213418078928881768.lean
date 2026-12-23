import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[2*or(1, n)]+n+1` -/
theorem A047282.P15213418078928881768.correct : A047282.P15213418078928881768.Spec := by
  intro n
  classical
  have hlor : ∀ j : ℕ, Nat.lor 1 j = j + (1 - j % 2) := by
    intro j
    apply Nat.eq_of_testBit_eq
    intro i
    rw [show Nat.lor 1 j = 1 ||| j from rfl, Nat.testBit_lor]
    cases i with
    | zero =>
      by_cases hj : j % 2 = 0
      · simp [Nat.testBit_zero, hj]
        omega
      · have hj1 : j % 2 = 1 := by omega
        simp [Nat.testBit_zero, hj1]
    | succ i =>
      have hdiv : (j + (1 - j % 2)) / 2 = j / 2 := by omega
      have hd1 : (1 : ℕ) / 2 = 0 := rfl
      simp only [Nat.testBit_succ, hdiv, hd1]
      simp
  have hf1 : ∀ j : ℕ, P15213418078928881768.f1 j = 2 * Nat.lor 1 j := by
    intro j
    simp only [P15213418078928881768.f1, SequenceMachineLib.memo_apply]
  have hf1mod : ∀ j : ℕ, (P15213418078928881768.f1 j) % 4 = 2 := by
    intro j
    rw [hf1, hlor]
    omega
  have hp_iff : ∀ x : ℕ, (∀ j, P15213418078928881768.f1 j ≠ x) ↔ x % 4 ≠ 2 := by
    intro x
    constructor
    · intro h hx
      have hjodd : (x / 2) % 2 = 1 := by omega
      have hlorx : Nat.lor 1 (x / 2) = x / 2 := by
        rw [hlor (x / 2), hjodd]
        simp
      apply h (x / 2)
      rw [hf1, hlorx]
      omega
    · intro hx j hjx
      apply hx
      rw [← hjx]
      exact hf1mod j
  have ha_eq : ∀ k : ℕ, P15213418078928881768.a k =
      Nat.nth (fun x => ∀ j, P15213418078928881768.f1 j ≠ x) k + (k + 1) := by
    intro k
    simp only [P15213418078928881768.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
  have hcount : ∀ m : ℕ,
      Nat.count (fun x => ∀ j, P15213418078928881768.f1 j ≠ x) m = m - (m + 1) / 4 := by
    intro m
    induction m with
    | zero => rfl
    | succ m IH =>
      rw [Nat.count_succ, IH]
      by_cases hm : m % 4 = 2
      · have hpm : ¬ ∀ j, P15213418078928881768.f1 j ≠ m :=
          fun hp => (hp_iff m).mp hp hm
        rw [if_neg hpm]
        omega
      · have hpm : ∀ j, P15213418078928881768.f1 j ≠ m := (hp_iff m).mpr hm
        rw [if_pos hpm]
        omega
  have hdecomp3 : n + 1 = 3 * ((n + 1) / 3) + ((n + 1) % 3) := by omega
  have hr3 : (n + 1) % 3 < 3 := by omega
  have hpC : ∀ j, P15213418078928881768.f1 j ≠ n + (n + 1) / 3 :=
    (hp_iff _).mpr (by omega)
  have hcountC : Nat.count (fun x => ∀ j, P15213418078928881768.f1 j ≠ x)
      (n + (n + 1) / 3) = n := by
    rw [hcount]
    omega
  have hnth : Nat.nth (fun x => ∀ j, P15213418078928881768.f1 j ≠ x) n =
      n + (n + 1) / 3 := by
    have h := Nat.nth_count (p := fun x => ∀ j, P15213418078928881768.f1 j ≠ x) hpC
    rw [hcountC] at h
    exact h
  have hfloor : ⌊((n : ℚ) + 1) / 3⌋ = (((n + 1) / 3 : ℕ) : ℤ) := by
    have hdecompQ : (n : ℚ) + 1 =
        3 * (((n + 1) / 3 : ℕ) : ℚ) + (((n + 1) % 3 : ℕ) : ℚ) := by
      exact_mod_cast hdecomp3
    have hr3Q : (((n + 1) % 3 : ℕ) : ℚ) < 3 := by exact_mod_cast hr3
    have hr0Q : (0 : ℚ) ≤ (((n + 1) % 3 : ℕ) : ℚ) := by
      exact_mod_cast Nat.zero_le ((n + 1) % 3)
    rw [Int.floor_eq_iff]
    simp only [Int.cast_natCast]
    push_cast
    constructor <;> linarith
  have hrhs : A047282 (n + 1) =
      (2 * ((n : ℤ) + 1) - 1) + ⌊((n : ℚ) + 1) / 3⌋ := rfl
  rw [ha_eq n, hnth, hrhs, hfloor]
  push_cast
  ring
