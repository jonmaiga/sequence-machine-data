import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∪[A047293(n+1), A016993(n)]` -/
theorem A047295.P8493461482874426788.correct : A047295.P8493461482874426788.Spec := by
  intro n
  classical
  have hf2 : ∀ j, A047295.P8493461482874426788.f2 j = ((7 * j + 1 : ℕ) : ℤ) := by
    intro j
    rfl
  have hf1 : ∀ j, A047295.P8493461482874426788.f1 j = (((7 * j + 3) / 4 : ℕ) : ℤ) := by
    intro j
    have ha1 : 2 * ((7 * j + 3) / 4) ≤ (7 * j + 3) / 2 := by omega
    have ha2 : (7 * j + 3) / 2 < 2 * ((7 * j + 3) / 4) + 2 := by omega
    have hceil : ⌈(7 * (j : ℚ) + 2) / 2⌉ = (((7 * j + 3) / 2 : ℕ) : ℤ) := by
      rw [Int.ceil_eq_iff]
      have hb1q : (2 : ℚ) * ((((7 * j + 3) / 2 : ℕ) : ℤ) : ℚ) ≤ 7 * (j : ℚ) + 3 := by
        have hb1 : 2 * ((7 * j + 3) / 2) ≤ 7 * j + 3 := by omega
        exact_mod_cast hb1
      have hb2q : 7 * (j : ℚ) + 2 ≤ (2 : ℚ) * ((((7 * j + 3) / 2 : ℕ) : ℤ) : ℚ) := by
        have hb2 : 7 * j + 2 ≤ 2 * ((7 * j + 3) / 2) := by omega
        exact_mod_cast hb2
      constructor <;> linarith
    have hfloor : ⌊((((7 * j + 3) / 2 : ℕ) : ℤ) : ℚ) / 2⌋ = (((7 * j + 3) / 4 : ℕ) : ℤ) := by
      rw [Int.floor_eq_iff]
      have ha1q : (2 : ℚ) * ((((7 * j + 3) / 4 : ℕ) : ℤ) : ℚ) ≤ ((((7 * j + 3) / 2 : ℕ) : ℤ) : ℚ) := by
        exact_mod_cast ha1
      have ha2q : ((((7 * j + 3) / 2 : ℕ) : ℤ) : ℚ) < 2 * ((((7 * j + 3) / 4 : ℕ) : ℤ) : ℚ) + 2 := by
        exact_mod_cast ha2
      constructor <;> linarith
    show ⌊(⌈(7 * (j : ℚ) + 2) / 2⌉ : ℚ) / 2⌋ = (((7 * j + 3) / 4 : ℕ) : ℤ)
    rw [hceil, hfloor]
  have hp_iff : ∀ x : ℕ, ((∃ j, A047295.P8493461482874426788.f1 j = (x : ℤ)) ∨ ∃ j, A047295.P8493461482874426788.f2 j = (x : ℤ)) ↔ x % 7 ≠ 3 ∧ x % 7 ≠ 5 := by
    intro x
    constructor
    · rintro (⟨j, hj⟩ | ⟨j, hj⟩)
      · rw [hf1] at hj
        have hjN : (7 * j + 3) / 4 = x := by exact_mod_cast hj
        have hj4 : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
        rcases hj4 with h | h | h | h <;> refine ⟨by omega, by omega⟩
      · rw [hf2] at hj
        have hjN : 7 * j + 1 = x := by exact_mod_cast hj
        refine ⟨by omega, by omega⟩
    · rintro ⟨h3, h5⟩
      have hx : x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 4 ∨ x % 7 = 6 := by omega
      rcases hx with h | h | h | h | h
      · left
        refine ⟨4 * (x / 7), ?_⟩
        rw [hf1]
        have hxeq : (7 * (4 * (x / 7)) + 3) / 4 = x := by omega
        exact_mod_cast hxeq
      · right
        refine ⟨x / 7, ?_⟩
        rw [hf2]
        have hxeq : 7 * (x / 7) + 1 = x := by omega
        exact_mod_cast hxeq
      · left
        refine ⟨4 * (x / 7) + 1, ?_⟩
        rw [hf1]
        have hxeq : (7 * (4 * (x / 7) + 1) + 3) / 4 = x := by omega
        exact_mod_cast hxeq
      · left
        refine ⟨4 * (x / 7) + 2, ?_⟩
        rw [hf1]
        have hxeq : (7 * (4 * (x / 7) + 2) + 3) / 4 = x := by omega
        exact_mod_cast hxeq
      · left
        refine ⟨4 * (x / 7) + 3, ?_⟩
        rw [hf1]
        have hxeq : (7 * (4 * (x / 7) + 3) + 3) / 4 = x := by omega
        exact_mod_cast hxeq
  set E : ℕ → ℕ := fun k => 7 * (k / 5) + (if k % 5 = 3 then 4 else if k % 5 = 4 then 6 else k % 5) with hEdef
  have hkey : ∀ k, Nat.count (fun x => (∃ j, A047295.P8493461482874426788.f1 j = (x : ℤ)) ∨ ∃ j, A047295.P8493461482874426788.f2 j = (x : ℤ)) (E k) = k ∧ ((∃ j, A047295.P8493461482874426788.f1 j = ((E k : ℕ) : ℤ)) ∨ ∃ j, A047295.P8493461482874426788.f2 j = ((E k : ℕ) : ℤ)) := by
    intro k
    induction k with
    | zero =>
      have hE0 : E 0 = 0 := by simp [hEdef]
      refine ⟨by simp [hEdef], ?_⟩
      apply (hp_iff (E 0)).mpr
      rw [hE0]
      constructor <;> simp
    | succ k ih =>
      obtain ⟨ihc, ihp⟩ := ih
      have hk5 : k % 5 = 0 ∨ k % 5 = 1 ∨ k % 5 = 2 ∨ k % 5 = 3 ∨ k % 5 = 4 := by omega
      have hstep : (E (k + 1) = E k + 1 ∧ ((∃ j, A047295.P8493461482874426788.f1 j = ((E (k + 1) : ℕ) : ℤ)) ∨ ∃ j, A047295.P8493461482874426788.f2 j = ((E (k + 1) : ℕ) : ℤ))) ∨ (E (k + 1) = E k + 2 ∧ ¬ ((∃ j, A047295.P8493461482874426788.f1 j = (((E k + 1 : ℕ)) : ℤ)) ∨ ∃ j, A047295.P8493461482874426788.f2 j = (((E k + 1 : ℕ)) : ℤ)) ∧ ((∃ j, A047295.P8493461482874426788.f1 j = ((E (k + 1) : ℕ) : ℤ)) ∨ ∃ j, A047295.P8493461482874426788.f2 j = ((E (k + 1) : ℕ) : ℤ))) := by
        rcases hk5 with hr | hr | hr | hr | hr
        · have hEk : E k = 7 * (k / 5) + 0 := by simp [hEdef, hr]
          have hEn : E (k + 1) = 7 * (k / 5) + 1 := by
            have hm : (k + 1) % 5 = 1 := by omega
            have hd : (k + 1) / 5 = k / 5 := by omega
            simp [hEdef, hm, hd]
          refine Or.inl ⟨by omega, ?_⟩
          apply (hp_iff _).mpr
          rw [hEn]
          constructor <;> omega
        · have hEk : E k = 7 * (k / 5) + 1 := by simp [hEdef, hr]
          have hEn : E (k + 1) = 7 * (k / 5) + 2 := by
            have hm : (k + 1) % 5 = 2 := by omega
            have hd : (k + 1) / 5 = k / 5 := by omega
            simp [hEdef, hm, hd]
          refine Or.inl ⟨by omega, ?_⟩
          apply (hp_iff _).mpr
          rw [hEn]
          constructor <;> omega
        · have hEk : E k = 7 * (k / 5) + 2 := by simp [hEdef, hr]
          have hEn : E (k + 1) = 7 * (k / 5) + 4 := by
            have hm : (k + 1) % 5 = 3 := by omega
            have hd : (k + 1) / 5 = k / 5 := by omega
            simp [hEdef, hm, hd]
          have hEmid : E k + 1 = 7 * (k / 5) + 3 := by omega
          refine Or.inr ⟨by omega, ?_, ?_⟩
          · intro hp
            have hmod := (hp_iff _).mp hp
            have hm7 : (E k + 1) % 7 = 3 := by rw [hEmid]; omega
            exact hmod.1 hm7
          · apply (hp_iff _).mpr
            rw [hEn]
            constructor <;> omega
        · have hEk : E k = 7 * (k / 5) + 4 := by simp [hEdef, hr]
          have hEn : E (k + 1) = 7 * (k / 5) + 6 := by
            have hm : (k + 1) % 5 = 4 := by omega
            have hd : (k + 1) / 5 = k / 5 := by omega
            simp [hEdef, hm, hd]
          have hEmid : E k + 1 = 7 * (k / 5) + 5 := by omega
          refine Or.inr ⟨by omega, ?_, ?_⟩
          · intro hp
            have hmod := (hp_iff _).mp hp
            have hm7 : (E k + 1) % 7 = 5 := by rw [hEmid]; omega
            exact hmod.2 hm7
          · apply (hp_iff _).mpr
            rw [hEn]
            constructor <;> omega
        · have hEk : E k = 7 * (k / 5) + 6 := by simp [hEdef, hr]
          have hEn : E (k + 1) = 7 * ((k / 5) + 1) := by
            have hm : (k + 1) % 5 = 0 := by omega
            have hd : (k + 1) / 5 = (k / 5) + 1 := by omega
            simp [hEdef, hm, hd]
          refine Or.inl ⟨by omega, ?_⟩
          apply (hp_iff _).mpr
          rw [hEn]
          constructor <;> omega
      rcases hstep with ⟨heq, hpnext⟩ | ⟨heq, hnotmid, hpnext⟩
      · refine ⟨?_, hpnext⟩
        rw [heq, Nat.count_succ, if_pos ihp, ihc]
      · refine ⟨?_, hpnext⟩
        have he2 : E k + 2 = (E k + 1) + 1 := by omega
        rw [heq, he2, Nat.count_succ, Nat.count_succ, if_pos ihp, if_neg hnotmid, ihc]
  have hogf0 : SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1] [1, -1, 0, 0, 0, -1, 1] 0 = 0 := by
    rw [SequenceMachineLib.ogf_zero]
    rfl
  have hogf1 : SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1] [1, -1, 0, 0, 0, -1, 1] 1 = 1 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hogf0]
  have hogf2 : SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1] [1, -1, 0, 0, 0, -1, 1] 2 = 2 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hogf0, hogf1]
  have hogf3 : SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1] [1, -1, 0, 0, 0, -1, 1] 3 = 4 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hogf0, hogf1, hogf2]
  have hogf4 : SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1] [1, -1, 0, 0, 0, -1, 1] 4 = 6 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hogf0, hogf1, hogf2, hogf3]
  have hogf5 : SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1] [1, -1, 0, 0, 0, -1, 1] 5 = 7 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hogf0, hogf1, hogf2, hogf3, hogf4]
  have hrec : ∀ n, 6 ≤ n → SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1] [1, -1, 0, 0, 0, -1, 1] n = SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1] [1, -1, 0, 0, 0, -1, 1] (n - 1) + SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1] [1, -1, 0, 0, 0, -1, 1] (n - 5) - SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1] [1, -1, 0, 0, 0, -1, 1] (n - 6) := by
    intro n hn
    have h := SequenceMachineLib.ogf_eq_lags [0, 1, 1, 2, 2, 1] [1, -1, 0, 0, 0, -1, 1] n (show 6 ≤ n from hn) (show 7 ≤ n + 1 by omega)
    simp [Finset.sum_range_succ] at h
    omega
  have hb : ∀ n, SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1] [1, -1, 0, 0, 0, -1, 1] n = ((E n : ℕ) : ℤ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 6
      · interval_cases n <;> simp [hEdef, hogf0, hogf1, hogf2, hogf3, hogf4, hogf5]
      · have hn6 : 6 ≤ n := by omega
        have hrecn := hrec n hn6
        have ih1 := ih (n - 1) (by omega)
        have ih5 := ih (n - 5) (by omega)
        have ih6 := ih (n - 6) (by omega)
        rw [hrecn, ih1, ih5, ih6]
        have hnat : E (n - 1) + E (n - 5) = E n + E (n - 6) := by
          have hr5 : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
          rcases hr5 with hr | hr | hr | hr | hr
          · have e_n : E n = 7 * (n / 5) + 0 := by simp [hEdef, hr]
            have e_n1 : E (n - 1) = 7 * ((n / 5) - 1) + 6 := by
              have hm : (n - 1) % 5 = 4 := by omega
              have hd : (n - 1) / 5 = (n / 5) - 1 := by omega
              simp [hEdef, hm, hd]
            have e_n5 : E (n - 5) = 7 * ((n / 5) - 1) + 0 := by
              have hm : (n - 5) % 5 = 0 := by omega
              have hd : (n - 5) / 5 = (n / 5) - 1 := by omega
              simp [hEdef, hm, hd]
            have e_n6 : E (n - 6) = 7 * ((n / 5) - 2) + 6 := by
              have hm : (n - 6) % 5 = 4 := by omega
              have hd : (n - 6) / 5 = (n / 5) - 2 := by omega
              simp [hEdef, hm, hd]
            rw [e_n, e_n1, e_n5, e_n6]
            omega
          · have e_n : E n = 7 * (n / 5) + 1 := by simp [hEdef, hr]
            have e_n1 : E (n - 1) = 7 * (n / 5) + 0 := by
              have hm : (n - 1) % 5 = 0 := by omega
              have hd : (n - 1) / 5 = n / 5 := by omega
              simp [hEdef, hm, hd]
            have e_n5 : E (n - 5) = 7 * ((n / 5) - 1) + 1 := by
              have hm : (n - 5) % 5 = 1 := by omega
              have hd : (n - 5) / 5 = (n / 5) - 1 := by omega
              simp [hEdef, hm, hd]
            have e_n6 : E (n - 6) = 7 * ((n / 5) - 1) + 0 := by
              have hm : (n - 6) % 5 = 0 := by omega
              have hd : (n - 6) / 5 = (n / 5) - 1 := by omega
              simp [hEdef, hm, hd]
            rw [e_n, e_n1, e_n5, e_n6]
            omega
          · have e_n : E n = 7 * (n / 5) + 2 := by simp [hEdef, hr]
            have e_n1 : E (n - 1) = 7 * (n / 5) + 1 := by
              have hm : (n - 1) % 5 = 1 := by omega
              have hd : (n - 1) / 5 = n / 5 := by omega
              simp [hEdef, hm, hd]
            have e_n5 : E (n - 5) = 7 * ((n / 5) - 1) + 2 := by
              have hm : (n - 5) % 5 = 2 := by omega
              have hd : (n - 5) / 5 = (n / 5) - 1 := by omega
              simp [hEdef, hm, hd]
            have e_n6 : E (n - 6) = 7 * ((n / 5) - 1) + 1 := by
              have hm : (n - 6) % 5 = 1 := by omega
              have hd : (n - 6) / 5 = (n / 5) - 1 := by omega
              simp [hEdef, hm, hd]
            rw [e_n, e_n1, e_n5, e_n6]
            omega
          · have e_n : E n = 7 * (n / 5) + 4 := by simp [hEdef, hr]
            have e_n1 : E (n - 1) = 7 * (n / 5) + 2 := by
              have hm : (n - 1) % 5 = 2 := by omega
              have hd : (n - 1) / 5 = n / 5 := by omega
              simp [hEdef, hm, hd]
            have e_n5 : E (n - 5) = 7 * ((n / 5) - 1) + 4 := by
              have hm : (n - 5) % 5 = 3 := by omega
              have hd : (n - 5) / 5 = (n / 5) - 1 := by omega
              simp [hEdef, hm, hd]
            have e_n6 : E (n - 6) = 7 * ((n / 5) - 1) + 2 := by
              have hm : (n - 6) % 5 = 2 := by omega
              have hd : (n - 6) / 5 = (n / 5) - 1 := by omega
              simp [hEdef, hm, hd]
            rw [e_n, e_n1, e_n5, e_n6]
            omega
          · have e_n : E n = 7 * (n / 5) + 6 := by simp [hEdef, hr]
            have e_n1 : E (n - 1) = 7 * (n / 5) + 4 := by
              have hm : (n - 1) % 5 = 3 := by omega
              have hd : (n - 1) / 5 = n / 5 := by omega
              simp [hEdef, hm, hd]
            have e_n5 : E (n - 5) = 7 * ((n / 5) - 1) + 6 := by
              have hm : (n - 5) % 5 = 4 := by omega
              have hd : (n - 5) / 5 = (n / 5) - 1 := by omega
              simp [hEdef, hm, hd]
            have e_n6 : E (n - 6) = 7 * ((n / 5) - 1) + 4 := by
              have hm : (n - 6) % 5 = 3 := by omega
              have hd : (n - 6) / 5 = (n / 5) - 1 := by omega
              simp [hEdef, hm, hd]
            rw [e_n, e_n1, e_n5, e_n6]
            omega
        have hcast := congrArg (fun t : ℕ => (t : ℤ)) hnat
        push_cast at hcast
        linarith [hcast]
  have hnth : Nat.nth (fun x => (∃ j, A047295.P8493461482874426788.f1 j = (x : ℤ)) ∨ ∃ j, A047295.P8493461482874426788.f2 j = (x : ℤ)) n = E n := by
    have hcount := Nat.nth_count (p := fun x => (∃ j, A047295.P8493461482874426788.f1 j = (x : ℤ)) ∨ ∃ j, A047295.P8493461482874426788.f2 j = (x : ℤ)) (hkey n).2
    rw [(hkey n).1] at hcount
    exact hcount
  have ha : A047295.P8493461482874426788.a n = E n := by
    simp only [A047295.P8493461482874426788.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    exact hnth
  rw [ha]
  have htarget : A047295 (n + 1) = SequenceMachineLib.ogf [0, 1, 1, 2, 2, 1] [1, -1, 0, 0, 0, -1, 1] n := by
    simp [A047295, A047295.P5352639374162182621.a, SequenceMachineLib.memo_apply]
  rw [htarget, hb n]
