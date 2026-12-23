import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `fp[n+1-round(n/6)]` -/
theorem A047263.P5961046074346006553.correct : A047263.P5961046074346006553.Spec := by
  intro n
  have hfloor6 : ∀ (j q : ℕ), q * 6 ≤ j + 3 → j + 3 < (q + 1) * 6 →
      ⌊(j : ℚ) / 6 + 1 / 2⌋ = (q : ℤ) := by
    intro j q h1 h2
    have hle : (q : ℚ) * 6 ≤ (j : ℚ) + 3 := by exact_mod_cast h1
    have hlt : (j : ℚ) + 3 < ((q : ℚ) + 1) * 6 := by exact_mod_cast h2
    rw [Int.floor_eq_iff]
    constructor <;> simp only [Int.cast_natCast] <;> linarith
  have hfloor5 : ∀ (n q : ℕ), q * 5 ≤ n + 2 → n + 2 < (q + 1) * 5 →
      ⌊((n : ℤ) - 3 : ℚ) / 5⌋ = (q : ℤ) - 1 := by
    intro n q h1 h2
    have hle : (q : ℚ) * 5 ≤ (n : ℚ) + 2 := by exact_mod_cast h1
    have hlt : (n : ℚ) + 2 < ((q : ℚ) + 1) * 5 := by exact_mod_cast h2
    rw [Int.floor_eq_iff]
    constructor <;> push_cast <;> linarith
  have hf : ∀ j : ℕ, P5961046074346006553.f1 j =
      (j : ℤ) + 1 - (((j + 3) / 6 : ℕ) : ℤ) := by
    intro j
    have hj_nonneg : (0 : ℚ) ≤ (j : ℚ) / 6 := by positivity
    simp only [P5961046074346006553.f1, SequenceMachineLib.memo_apply]
    unfold SequenceMachineLib.roundAway
    rw [if_pos hj_nonneg,
      hfloor6 j ((j + 3) / 6) (Nat.div_mul_le_self _ _) (by omega)]
  have hp_top : (n : ℤ) < P5961046074346006553.f1 (n + (n + 2) / 5) := by
    rw [hf]
    omega
  have hnot : ∀ j < n + (n + 2) / 5, ¬ (n : ℤ) < P5961046074346006553.f1 j := by
    intro j hj
    rw [hf j]
    omega
  have hcount_zero : ∀ k : ℕ,
      (∀ j < k, ¬ (n : ℤ) < P5961046074346006553.f1 j) →
      Nat.count (fun j : ℕ => (n : ℤ) < P5961046074346006553.f1 j) k = 0 := by
    intro k
    induction k with
    | zero =>
      intro _
      rfl
    | succ k ih =>
      intro hk
      have ih' := ih (fun j hj => hk j (by omega))
      have hk' := hk k (Nat.lt_succ_self k)
      rw [Nat.count_succ, ih', if_neg hk']
  have hnth : Nat.nth (fun j : ℕ => (n : ℤ) < P5961046074346006553.f1 j) 0 =
      n + (n + 2) / 5 := by
    have h := Nat.nth_count
      (p := fun j : ℕ => (n : ℤ) < P5961046074346006553.f1 j) hp_top
    rw [hcount_zero (n + (n + 2) / 5) hnot] at h
    exact h
  have hfloor_target : ⌊((n : ℤ) - 3 : ℚ) / 5⌋ =
      (((n + 2) / 5 : ℕ) : ℤ) - 1 :=
    hfloor5 n ((n + 2) / 5) (Nat.div_mul_le_self _ _) (by omega)
  have htarget : A047263 (n + 1) = ((n + (n + 2) / 5 : ℕ) : ℤ) := by
    simp only [A047263, A047263.P10177617567604490545.a,
      SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
    rw [hfloor_target]
    omega
  have ha_eq : P5961046074346006553.a n = n + (n + 2) / 5 := by
    show SequenceMachineLib.nth (fun j : ℕ => (n : ℤ) < P5961046074346006553.f1 j) 0 = _
    rw [SequenceMachineLib.nth_eq, hnth]
  rw [ha_eq, htarget]
