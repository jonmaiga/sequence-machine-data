import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `fp[(n+2)/3+n]+n` -/
theorem A047379.P4072036765538505521.correct : A047379.P4072036765538505521.Spec := by
  intro n
  have hpp : ∀ j : ℕ, ((n : ℚ) < P4072036765538505521.f1 j) ↔ (3 * n + 2) / 4 ≤ j := by
    intro j
    have hq : ((n : ℚ) < P4072036765538505521.f1 j) ↔ 3 * n < 4 * j + 2 := by
      simp only [P4072036765538505521.f1, SequenceMachineLib.memo_apply]
      push_cast
      constructor
      · intro h
        have h' : 3 * (n : ℚ) < 4 * (j : ℚ) + 2 := by linarith
        exact_mod_cast h'
      · intro h
        have h' : 3 * (n : ℚ) < 4 * (j : ℚ) + 2 := by exact_mod_cast h
        linarith
    rw [hq]
    omega
  have hpm : (fun j => (n : ℚ) < P4072036765538505521.f1 j) ((3 * n + 2) / 4) :=
    (hpp _).mpr le_rfl
  have hcount_all : ∀ m : ℕ, m ≤ (3 * n + 2) / 4 →
      Nat.count (fun j => (n : ℚ) < P4072036765538505521.f1 j) m = 0 := by
    intro m
    induction m with
    | zero =>
      intro _
      rfl
    | succ m ih =>
      intro hm
      have hm' : m ≤ (3 * n + 2) / 4 := by omega
      have hnot : ¬ ((n : ℚ) < P4072036765538505521.f1 m) := by
        intro hp
        have hle := (hpp m).mp hp
        omega
      simp [Nat.count_succ, ih hm', hnot]
  have hcount : Nat.count (fun j => (n : ℚ) < P4072036765538505521.f1 j) ((3 * n + 2) / 4) = 0 :=
    hcount_all _ le_rfl
  have hnth : Nat.nth (fun j => (n : ℚ) < P4072036765538505521.f1 j) 0 = (3 * n + 2) / 4 := by
    have h := Nat.nth_count (p := fun j => (n : ℚ) < P4072036765538505521.f1 j) hpm
    rw [hcount] at h
    exact h
  simp only [P4072036765538505521.a, A047379, P17549480005259058231.a,
    SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq, Nat.add_sub_cancel]
  rw [hnth]
  have hle : 4 * ((3 * n + 2) / 4 + n) ≤ 7 * n + 2 := by omega
  have hlt : 7 * n + 2 < 4 * ((3 * n + 2) / 4 + n) + 4 := by omega
  have hleQ : (((4 * ((3 * n + 2) / 4 + n) : ℕ) : ℤ) : ℚ) ≤ (((7 * n + 2 : ℕ) : ℤ) : ℚ) := by
    exact_mod_cast hle
  have hltQ : (((7 * n + 2 : ℕ) : ℤ) : ℚ) < (((4 * ((3 * n + 2) / 4 + n) + 4 : ℕ) : ℤ) : ℚ) := by
    exact_mod_cast hlt
  symm
  rw [Int.floor_eq_iff]
  push_cast at hleQ hltQ ⊢
  constructor <;> linarith
