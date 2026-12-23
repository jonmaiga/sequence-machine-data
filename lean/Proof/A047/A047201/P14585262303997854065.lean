import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `fp[n-n/5]` -/
theorem A047201.P14585262303997854065.correct : A047201.P14585262303997854065.Spec := by
  intro n
  set m := 5 * n / 4 + 1 with hm
  have hle : 4 * (5 * n / 4) ≤ 5 * n := by omega
  have hlt : 5 * n < 4 * m := by omega
  have hps : (n : ℚ) < P14585262303997854065.f1 m := by
    simp only [P14585262303997854065.f1, SequenceMachineLib.memo_apply]
    have hc : ((5 * n : ℕ) : ℚ) < ((4 * m : ℕ) : ℚ) := by exact_mod_cast hlt
    push_cast at hc
    linarith
  have hp_not : ∀ j : ℕ, j < m → ¬ (n : ℚ) < P14585262303997854065.f1 j := by
    intro j hj h
    simp only [P14585262303997854065.f1, SequenceMachineLib.memo_apply] at h
    have hc : ((5 * n : ℕ) : ℚ) < ((4 * j : ℕ) : ℚ) := by
      push_cast
      linarith
    have hNat : 5 * n < 4 * j := by exact_mod_cast hc
    omega
  have hcount_aux : ∀ k : ℕ, k ≤ m →
      Nat.count (fun j => (n : ℚ) < P14585262303997854065.f1 j) k = 0 := by
    intro k
    induction k with
    | zero =>
      intro _
      rfl
    | succ k ih =>
      intro hk
      rw [Nat.count_succ, ih (by omega)]
      have hknot : ¬ (n : ℚ) < P14585262303997854065.f1 k := hp_not k (by omega)
      simp [hknot]
  have hcount : Nat.count (fun j => (n : ℚ) < P14585262303997854065.f1 j) m = 0 :=
    hcount_aux _ le_rfl
  have hnth : Nat.nth (fun j => (n : ℚ) < P14585262303997854065.f1 j) 0 = m := by
    have h := Nat.nth_count (p := fun j => (n : ℚ) < P14585262303997854065.f1 j) hps
    rw [hcount] at h
    exact h
  unfold P14585262303997854065.a
  unfold A047201
  unfold A047201.P7922111329250007855.a
  simp only [SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq, hnth,
    Nat.add_sub_cancel, Nat.succ_sub_one]
  have hm_eq : m = n + (n + 4) / 4 := by omega
  have hqle : 4 * ((n + 4) / 4) ≤ n + 4 := by omega
  have hqlt : n + 4 < 4 * ((n + 4) / 4 + 1) := by omega
  have hfloor : ⌊((n : ℚ) + 4) / 4⌋ = (((n + 4) / 4 : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff]
    simp only [Int.cast_natCast]
    constructor
    · rw [le_div_iff₀ (show (0 : ℚ) < 4 by norm_num)]
      have hc : ((4 * ((n + 4) / 4) : ℕ) : ℚ) ≤ ((n + 4 : ℕ) : ℚ) := by
        exact_mod_cast hqle
      push_cast at hc
      linarith
    · rw [div_lt_iff₀ (show (0 : ℚ) < 4 by norm_num)]
      have hc : ((n + 4 : ℕ) : ℚ) < ((4 * ((n + 4) / 4 + 1) : ℕ) : ℚ) := by
        exact_mod_cast hqlt
      push_cast at hc
      linarith
  rw [hm_eq, hfloor]
  push_cast
  ring
