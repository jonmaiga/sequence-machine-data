import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `lt[val(n+6, 6), 1]` -/
theorem A047253.P8069069125165760172.correct : A047253.P8069069125165760172.Spec := by
  have hval : ∀ l : ℕ, 0 < l → (SequenceMachineLib.valuation l 6 = 0 ↔ ¬ 6 ∣ l) := by
    intro l hl
    unfold SequenceMachineLib.valuation
    split_ifs with h
    · constructor
      · intro hh
        simp at hh
      · intro hh
        exact absurd h.2.2 hh
    · constructor
      · intro _ hdvd
        exact h ⟨by norm_num, hl, hdvd⟩
      · intro _
        rfl
  have hp_iff : ∀ j : ℕ, P8069069125165760172.f1 j < P8069069125165760172.f2 j ↔ ¬ 6 ∣ j := by
    intro j
    simp only [P8069069125165760172.f1, P8069069125165760172.f2, SequenceMachineLib.memo_apply]
    have hv := hval (j + 6) (by omega)
    constructor
    · intro hlt
      have hz : SequenceMachineLib.valuation (j + 6) 6 = 0 := by omega
      have hdvdnot : ¬ 6 ∣ j + 6 := hv.mp hz
      intro hdvd
      apply hdvdnot
      exact dvd_add hdvd (by norm_num)
    · intro hnd
      have hz : SequenceMachineLib.valuation (j + 6) 6 = 0 := by
        apply hv.mpr
        intro hdvd
        apply hnd
        obtain ⟨k, hk⟩ := hdvd
        refine ⟨k - 1, ?_⟩
        omega
      omega
  have hfun : (fun j => P8069069125165760172.f1 j < P8069069125165760172.f2 j) = (fun j => ¬ 6 ∣ j) := by
    funext j
    exact propext (hp_iff j)
  have hcount : ∀ m : ℕ, Nat.count (fun j => ¬ 6 ∣ j) m = m - (m + 5) / 6 := by
    intro m
    induction m with
    | zero => simp [Nat.count]
    | succ m ih =>
      have hcs : Nat.count (fun j => ¬ 6 ∣ j) (m + 1)
          = Nat.count (fun j => ¬ 6 ∣ j) m + (if ¬ 6 ∣ m then 1 else 0) := by
        first
          | exact Nat.count_succ _ _
          | exact Nat.count_succ _
          | simp [Nat.count, Finset.range_succ]
      rw [hcs, ih]
      by_cases h6 : m % 6 = 0
      · have hdvd : 6 ∣ m := Nat.dvd_of_mod_eq_zero h6
        have hq : ¬ (¬ 6 ∣ m) := not_not_intro hdvd
        rw [if_neg hq]
        omega
      · have hdvd : ¬ 6 ∣ m := by
          intro hd
          apply h6
          obtain ⟨k, hk⟩ := hd
          omega
        rw [if_pos hdvd]
        omega
  intro n
  have hm_p : ¬ 6 ∣ n + (n + 5) / 5 := by
    intro hd
    obtain ⟨k, hk⟩ := hd
    omega
  have hm_count : Nat.count (fun j => ¬ 6 ∣ j) (n + (n + 5) / 5) = n := by
    rw [hcount]
    omega
  have hnth : Nat.nth (fun j => ¬ 6 ∣ j) (Nat.count (fun j => ¬ 6 ∣ j) (n + (n + 5) / 5))
      = n + (n + 5) / 5 := Nat.nth_count hm_p
  rw [hm_count] at hnth
  have hn_eq : Nat.nth (fun j => ¬ 6 ∣ j) n = n + (n + 5) / 5 := hnth
  have hfloor : ⌊((n : ℚ) + 5) / 5⌋ = (((n + 5) / 5 : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff]
    constructor
    · rw [le_div_iff₀ (by norm_num : (0 : ℚ) < 5)]
      exact_mod_cast (show ((n + 5) / 5) * 5 ≤ n + 5 by omega)
    · rw [div_lt_iff₀ (by norm_num : (0 : ℚ) < 5)]
      exact_mod_cast (show n + 5 < (((n + 5) / 5) + 1) * 5 by omega)
  have ha : P8069069125165760172.a n = n + (n + 5) / 5 := by
    simp only [P8069069125165760172.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq, hfun]
    exact hn_eq
  have hRhs : A047253 (n + 1) = ((n + (n + 5) / 5 : ℕ) : ℤ) := by
    simp only [A047253, A047253.P308557480160559524.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
    push_cast
    rw [hfloor]
    omega
  rw [hRhs, ha]
