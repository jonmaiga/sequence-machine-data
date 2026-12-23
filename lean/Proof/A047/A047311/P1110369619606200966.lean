import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∪[A047288(n+1), A047374(n+1)]` -/
theorem A047311.P1110369619606200966.correct : A047311.P1110369619606200966.Spec := by
  classical
  intro n
  have hc_rec : ∀ k, 4 ≤ k →
      A047311.P14346593823484831739.a k =
      A047311.P14346593823484831739.a (k - 1) + A047311.P14346593823484831739.a (k - 3) -
        A047311.P14346593823484831739.a (k - 4) := by
    intro k hk
    simp only [A047311.P14346593823484831739.a]
    rw [SequenceMachineLib.rec_of_le ([4, 5, 6, 11] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (by simpa using hk)]
    simp [show k - 1 < k by omega, show k - 3 < k by omega, show k - 4 < k by omega]
  have hc : ∀ k, A047311.P14346593823484831739.a k =
      ((7 * (k / 3) + 4 + k % 3 : ℕ) : ℤ) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 4
      · interval_cases k <;>
          simp [A047311.P14346593823484831739.a, SequenceMachineLib.rec_of_lt]
      · have hk4 : 4 ≤ k := by omega
        have ih1 := ih (k - 1) (by omega)
        have ih3 := ih (k - 3) (by omega)
        have ih4 := ih (k - 4) (by omega)
        rw [hc_rec k hk4, ih1, ih3, ih4]
        push_cast
        omega
  have ha_rec : ∀ k, 1 ≤ k → A047288.P5430313875407042524.a k =
      (7 * (k + 1) : ℤ) - A047288.P5430313875407042524.a (k - 1) - 4 := by
    intro k hk
    simp only [A047288.P5430313875407042524.a]
    rw [SequenceMachineLib.rec_of_le ([4] : List ℤ)
      (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 4) (by simpa using hk)]
    simp [show k - 1 < k by omega]
  have ha_formula : ∀ j, A047288.P5430313875407042524.a j =
      ((7 * (j / 2) + 4 + 2 * (j % 2) : ℕ) : ℤ) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      by_cases hj : j = 0
      · subst hj
        simp [A047288.P5430313875407042524.a, SequenceMachineLib.rec_of_lt]
      · have hj1 : 1 ≤ j := by omega
        have ih' := ih (j - 1) (by omega)
        rw [ha_rec j hj1, ih']
        push_cast
        omega
  have hf1 : ∀ j, P1110369619606200966.f1 j =
      ((7 * (j / 2) + 4 + 2 * (j % 2) : ℕ) : ℤ) := by
    intro j
    have hfj : P1110369619606200966.f1 j = A047288.P5430313875407042524.a j := by
      simp [P1110369619606200966.f1, A047288]
    rw [hfj]
    exact ha_formula j
  have ho0 : SequenceMachineLib.ogf ([4, 1, 2] : List ℤ) ([1, -1, -1, 1] : List ℤ) 0 = 4 := by
    simp [SequenceMachineLib.ogf_zero]
  have ho1 : SequenceMachineLib.ogf ([4, 1, 2] : List ℤ) ([1, -1, -1, 1] : List ℤ) 1 = 5 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, ho0]
  have ho2 : SequenceMachineLib.ogf ([4, 1, 2] : List ℤ) ([1, -1, -1, 1] : List ℤ) 2 = 11 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, ho0, ho1]
  have hb_rec : ∀ k, 3 ≤ k → A047374.P4917687810506494208.a k =
      A047374.P4917687810506494208.a (k - 1) + A047374.P4917687810506494208.a (k - 2) -
        A047374.P4917687810506494208.a (k - 3) := by
    intro k hk
    have h := SequenceMachineLib.ogf_eq_lags ([4, 1, 2] : List ℤ)
      ([1, -1, -1, 1] : List ℤ) k (by simp; omega) (by simp; omega)
    simp only [A047374.P4917687810506494208.a, SequenceMachineLib.memo_apply]
    rw [h]
    norm_num [Finset.sum_range_succ] <;> ring
  have hb_formula : ∀ j, A047374.P4917687810506494208.a j =
      ((7 * (j / 2) + 4 + j % 2 : ℕ) : ℤ) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      by_cases hj : j < 3
      · interval_cases j <;>
          simp [A047374.P4917687810506494208.a, ho0, ho1, ho2]
      · have hj3 : 3 ≤ j := by omega
        have ih1 := ih (j - 1) (by omega)
        have ih2 := ih (j - 2) (by omega)
        have ih3 := ih (j - 3) (by omega)
        rw [hb_rec j hj3, ih1, ih2, ih3]
        push_cast
        omega
  have hf2 : ∀ j, P1110369619606200966.f2 j =
      ((7 * (j / 2) + 4 + j % 2 : ℕ) : ℤ) := by
    intro j
    have hfj : P1110369619606200966.f2 j = A047374.P4917687810506494208.a j := by
      simp [P1110369619606200966.f2, A047374]
    rw [hfj]
    exact hb_formula j
  simp only [P1110369619606200966.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
  set p : ℕ → Prop := fun x => (∃ j, P1110369619606200966.f1 j = (x : ℤ)) ∨
    ∃ j, P1110369619606200966.f2 j = (x : ℤ) with hpdef
  have hp_iff : ∀ x, p x ↔ ∃ m, 7 * (m / 3) + 4 + m % 3 = x := by
    intro x
    constructor
    · intro hx
      simp only [hpdef] at hx
      rcases hx with ⟨j, hj⟩ | ⟨j, hj⟩
      · have hr : j % 2 = 0 ∨ j % 2 = 1 := by
          have hlt := Nat.mod_lt j (show 0 < 2 by norm_num)
          omega
        have hnat : 7 * (j / 2) + 4 + 2 * (j % 2) = x := by
          have hcast : ((7 * (j / 2) + 4 + 2 * (j % 2) : ℕ) : ℤ) = (x : ℤ) :=
            (hf1 j).symm.trans hj
          exact_mod_cast hcast
        rcases hr with hr | hr
        · refine ⟨3 * (j / 2), ?_⟩
          omega
        · refine ⟨3 * (j / 2) + 2, ?_⟩
          omega
      · have hr : j % 2 = 0 ∨ j % 2 = 1 := by
          have hlt := Nat.mod_lt j (show 0 < 2 by norm_num)
          omega
        have hnat : 7 * (j / 2) + 4 + j % 2 = x := by
          have hcast : ((7 * (j / 2) + 4 + j % 2 : ℕ) : ℤ) = (x : ℤ) :=
            (hf2 j).symm.trans hj
          exact_mod_cast hcast
        rcases hr with hr | hr
        · refine ⟨3 * (j / 2), ?_⟩
          omega
        · refine ⟨3 * (j / 2) + 1, ?_⟩
          omega
    · rintro ⟨m, rfl⟩
      have hr : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by
        have hlt := Nat.mod_lt m (show 0 < 3 by norm_num)
        omega
      rcases hr with hr | hr | hr
      · simp only [hpdef]
        left
        refine ⟨2 * (m / 3), ?_⟩
        rw [hf1]
        have hnat : 7 * ((2 * (m / 3)) / 2) + 4 + 2 * ((2 * (m / 3)) % 2) =
            7 * (m / 3) + 4 + m % 3 := by omega
        rw [hnat]
      · simp only [hpdef]
        right
        refine ⟨2 * (m / 3) + 1, ?_⟩
        rw [hf2]
        have hnat : 7 * ((2 * (m / 3) + 1) / 2) + 4 + (2 * (m / 3) + 1) % 2 =
            7 * (m / 3) + 4 + m % 3 := by omega
        rw [hnat]
      · simp only [hpdef]
        left
        refine ⟨2 * (m / 3) + 1, ?_⟩
        rw [hf1]
        have hnat : 7 * ((2 * (m / 3) + 1) / 2) + 4 + 2 * ((2 * (m / 3) + 1) % 2) =
            7 * (m / 3) + 4 + m % 3 := by omega
        rw [hnat]
  have hgmono : StrictMono (fun m : ℕ => 7 * (m / 3) + 4 + m % 3) := by
    intro a b hab
    show 7 * (a / 3) + 4 + a % 3 < 7 * (b / 3) + 4 + b % 3
    omega
  have hcount : Nat.count p (7 * (n / 3) + 4 + n % 3) = n := by
    rw [Nat.count_eq_card_filter_range]
    have hfilter : Finset.filter p (Finset.range (7 * (n / 3) + 4 + n % 3)) =
        (Finset.range n).image (fun m : ℕ => 7 * (m / 3) + 4 + m % 3) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hxlt, hxP⟩
        obtain ⟨m, hm⟩ := (hp_iff x).mp hxP
        refine ⟨m, ?_, hm⟩
        by_contra hge
        have hnm : n ≤ m := by omega
        have hle : 7 * (n / 3) + 4 + n % 3 ≤ 7 * (m / 3) + 4 + m % 3 :=
          hgmono.monotone hnm
        omega
      · rintro ⟨m, hmn, rfl⟩
        constructor
        · exact hgmono hmn
        · exact (hp_iff _).mpr ⟨m, rfl⟩
    rw [hfilter, Finset.card_image_of_injective _ hgmono.injective, Finset.card_range]
  have hpgn : p (7 * (n / 3) + 4 + n % 3) := (hp_iff _).mpr ⟨n, rfl⟩
  have hnth : Nat.nth p n = 7 * (n / 3) + 4 + n % 3 := by
    have h := Nat.nth_count hpgn
    rw [hcount] at h
    exact h
  rw [hnth]
  simp [A047311, hc n]
