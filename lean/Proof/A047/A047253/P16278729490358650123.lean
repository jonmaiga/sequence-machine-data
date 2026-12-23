import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `fp[n-n/6]` -/
theorem A047253.P16278729490358650123.correct : A047253.P16278729490358650123.Spec := by
  intro n
  have hf1 : ∀ j, P16278729490358650123.f1 j = (j : ℚ) - (j : ℚ) / 6 := by
    intro j
    simp only [P16278729490358650123.f1, SequenceMachineLib.memo_apply]
  have hnat_succ : 6 * n < 5 * (n + n / 5 + 1) := by omega
  have hp_succ : (n : ℚ) < P16278729490358650123.f1 (n + n / 5 + 1) := by
    rw [hf1]
    have hr : (6 : ℚ) * (n : ℚ) < 5 * (((n + n / 5 + 1 : ℕ) : ℚ)) := by
      exact_mod_cast hnat_succ
    push_cast at hr
    push_cast
    linarith
  have hp_min : ∀ j, j < n + n / 5 + 1 → ¬ ((n : ℚ) < P16278729490358650123.f1 j) := by
    intro j hj hlt
    rw [hf1 j] at hlt
    have hnat : 5 * j ≤ 6 * n := by omega
    have hr : (5 : ℚ) * (j : ℚ) ≤ 6 * (n : ℚ) := by
      exact_mod_cast hnat
    linarith
  have hcount_zero : ∀ m : ℕ, (∀ j, j < m → ¬ ((n : ℚ) < P16278729490358650123.f1 j)) →
      Nat.count (fun j => (n : ℚ) < P16278729490358650123.f1 j) m = 0 := by
    intro m
    induction m with
    | zero =>
        intro _
        simp
    | succ m ih =>
        intro h
        have hmneg : ¬ ((n : ℚ) < P16278729490358650123.f1 m) := h m (by omega)
        have ih' := ih (fun j hj => h j (by omega))
        simp [Nat.count_succ, ih', hmneg]
  have hcount : Nat.count (fun j => (n : ℚ) < P16278729490358650123.f1 j) (n + n / 5 + 1) = 0 :=
    hcount_zero _ hp_min
  have hnth : Nat.nth (fun j => (n : ℚ) < P16278729490358650123.f1 j) 0 = n + n / 5 + 1 := by
    have h := Nat.nth_count (p := fun j => (n : ℚ) < P16278729490358650123.f1 j) hp_succ
    rw [hcount] at h
    exact h
  have hnth0 : SequenceMachineLib.nth (fun j => (n : ℚ) < P16278729490358650123.f1 j) 0 =
      n + n / 5 + 1 := by
    rw [SequenceMachineLib.nth_eq]
    exact hnth
  have ha : P16278729490358650123.a n = n + n / 5 + 1 := by
    simp only [P16278729490358650123.a, SequenceMachineLib.memo_apply]
    exact hnth0
  have hdecomp : n = 5 * (n / 5) + n % 5 := by omega
  have hnr : (n : ℚ) = 5 * ((n / 5 : ℕ) : ℚ) + ((n % 5 : ℕ) : ℚ) := by
    exact_mod_cast hdecomp
  have hr_lt : n % 5 < 5 := Nat.mod_lt n (by norm_num)
  have hr0 : (0 : ℚ) ≤ ((n % 5 : ℕ) : ℚ) := by
    exact_mod_cast Nat.zero_le _
  have hr5 : ((n % 5 : ℕ) : ℚ) < 5 := by
    exact_mod_cast hr_lt
  have hfloor : ⌊((n : ℚ) + 5) / 5⌋ = ((n / 5 : ℕ) : ℤ) + 1 := by
    rw [Int.floor_eq_iff]
    simp only [Int.cast_add, Int.cast_natCast, Int.cast_one]
    constructor <;> linarith
  rw [ha]
  simp only [A047253, A047253.P308557480160559524.a,
    SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  rw [hfloor]
  simp only [Nat.cast_add, Nat.cast_one]
  ring
