import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∪[2*n, comp[3*n]]` -/
theorem A047263.P16330359962956828260.correct : A047263.P16330359962956828260.Spec := by
  classical
  intro n
  set q : ℕ → Prop := fun x => ∀ j, P16330359962956828260.f3 j ≠ x with hqdef
  set p : ℕ → Prop := fun x => (∃ j, P16330359962956828260.f1 j = x) ∨
    ∃ j, P16330359962956828260.f2 j = x with hpdef
  set h : ℕ → ℕ := fun n => n + n / 2 + 1 with hhdef
  set g : ℕ → ℕ := fun n => n + (n + 2) / 5 with hgdef
  have hf1 : ∀ j, P16330359962956828260.f1 j = 2 * j := by
    intro j
    simp only [P16330359962956828260.f1, SequenceMachineLib.memo_apply]
  have hf3 : ∀ j, P16330359962956828260.f3 j = 3 * j := by
    intro j
    simp only [P16330359962956828260.f3, SequenceMachineLib.memo_apply]
  have hh_even : ∀ k, h (2 * k) = 3 * k + 1 := by
    intro k
    simp only [hhdef]
    omega
  have hh_odd : ∀ k, h (2 * k + 1) = 3 * k + 2 := by
    intro k
    simp only [hhdef]
    omega
  have hhmono : StrictMono h := by
    apply strictMono_nat_of_lt_succ
    intro m
    simp only [hhdef]
    omega
  have hgmono : StrictMono g := by
    apply strictMono_nat_of_lt_succ
    intro m
    simp only [hgdef]
    omega
  have count_aux : ∀ (s : ℕ → Prop) [DecidablePred s] (u : ℕ → ℕ), StrictMono u →
      (∀ x, s x ↔ ∃ m, u m = x) → ∀ m, Nat.count s (u m) = m := by
    intro s inst u hu hsu m
    rw [Nat.count_eq_card_filter_range]
    have hfilter : Finset.filter s (Finset.range (u m)) =
        (Finset.range m).image u := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hxlt, hxP⟩
        obtain ⟨k, hk⟩ := (hsu x).mp hxP
        refine ⟨k, ?_, hk⟩
        by_contra hge
        have hnm : m ≤ k := by omega
        have hle : u m ≤ u k := hu.monotone hnm
        rw [hk] at hle
        omega
      · rintro ⟨k, hkm, rfl⟩
        exact ⟨hu hkm, (hsu _).mpr ⟨k, rfl⟩⟩
    rw [hfilter, Finset.card_image_of_injective _ hu.injective,
      Finset.card_range]
  have hq_iff : ∀ x, q x ↔ ∃ m, h m = x := by
    intro x
    constructor
    · intro hx
      have hx' : ∀ j, P16330359962956828260.f3 j ≠ x := hx
      have hnot3 : x % 3 ≠ 0 := by
        intro h0
        have hdvd : 3 ∣ x := Nat.dvd_of_mod_eq_zero h0
        obtain ⟨k, hk⟩ := hdvd
        have hcontra := hx' k
        rw [hf3 k, hk] at hcontra
        exact hcontra rfl
      have hcases : x % 3 = 1 ∨ x % 3 = 2 := by omega
      rcases hcases with hcase | hcase
      · refine ⟨2 * (x / 3), ?_⟩
        rw [hh_even (x / 3)]
        omega
      · refine ⟨2 * (x / 3) + 1, ?_⟩
        rw [hh_odd (x / 3)]
        omega
    · rintro ⟨m, rfl⟩
      show ∀ j, P16330359962956828260.f3 j ≠ h m
      intro j hj
      rw [hf3 j] at hj
      obtain ⟨k, rfl | rfl⟩ : ∃ k, m = 2 * k ∨ m = 2 * k + 1 :=
        ⟨m / 2, by omega⟩
      · rw [hh_even k] at hj
        omega
      · rw [hh_odd k] at hj
        omega
  have hcount_h : ∀ m, Nat.count q (h m) = m :=
    count_aux q h hhmono hq_iff
  have hf2_eq : ∀ j, P16330359962956828260.f2 j = h j := by
    intro j
    have hqhj : q (h j) := (hq_iff _).mpr ⟨j, rfl⟩
    have hnth := Nat.nth_count hqhj
    rw [hcount_h j] at hnth
    simp only [P16330359962956828260.f2, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
    show Nat.nth q j = h j
    exact hnth
  have hgmod : ∀ m, g m % 6 ≠ 3 := by
    intro m
    obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 5 ∧ m = 5 * k + r :=
      ⟨m / 5, m % 5, by omega, by omega⟩
    interval_cases r <;> simp only [hgdef] <;> omega
  have hg_iff : ∀ x, (∃ m, g m = x) ↔ x % 6 ≠ 3 := by
    intro x
    constructor
    · rintro ⟨m, rfl⟩
      exact hgmod m
    · intro hx6
      obtain ⟨t, s, hs, rfl⟩ : ∃ t s, s < 6 ∧ x = 6 * t + s :=
        ⟨x / 6, x % 6, by omega, by omega⟩
      interval_cases s
      · refine ⟨5 * t, ?_⟩
        simp only [hgdef]
        omega
      · refine ⟨5 * t + 1, ?_⟩
        simp only [hgdef]
        omega
      · refine ⟨5 * t + 2, ?_⟩
        simp only [hgdef]
        omega
      · exfalso
        apply hx6
        omega
      · refine ⟨5 * t + 3, ?_⟩
        simp only [hgdef]
        omega
      · refine ⟨5 * t + 4, ?_⟩
        simp only [hgdef]
        omega
  have hp_iff : ∀ x, p x ↔ ∃ m, g m = x := by
    intro x
    constructor
    · intro hx
      have hx' : (∃ j, P16330359962956828260.f1 j = x) ∨
          ∃ j, P16330359962956828260.f2 j = x := hx
      rcases hx' with ⟨j, hj⟩ | ⟨j, hj⟩
      · apply (hg_iff x).mpr
        rw [hf1 j] at hj
        omega
      · apply (hg_iff x).mpr
        rw [hf2_eq j] at hj
        obtain ⟨k, rfl | rfl⟩ : ∃ k, j = 2 * k ∨ j = 2 * k + 1 :=
          ⟨j / 2, by omega⟩
        · rw [hh_even k] at hj
          omega
        · rw [hh_odd k] at hj
          omega
    · intro hx
      have hx6 : x % 6 ≠ 3 := (hg_iff x).mp hx
      show (∃ j, P16330359962956828260.f1 j = x) ∨
        ∃ j, P16330359962956828260.f2 j = x
      by_cases heven : x % 2 = 0
      · left
        refine ⟨x / 2, ?_⟩
        rw [hf1]
        omega
      · right
        have hqx : q x := by
          show ∀ j, P16330359962956828260.f3 j ≠ x
          intro j hj
          rw [hf3 j] at hj
          have hx2 : x % 2 = 1 := by omega
          have hx6' : x % 6 = 3 := by omega
          exact hx6 hx6'
        obtain ⟨m, hm⟩ := (hq_iff x).mp hqx
        exact ⟨m, by rw [hf2_eq m]; exact hm⟩
  have hcount_g : ∀ m, Nat.count p (g m) = m :=
    count_aux p g hgmono hp_iff
  have hnth : Nat.nth p n = g n := by
    have hpgn : p (g n) := (hp_iff _).mpr ⟨n, rfl⟩
    have hh := Nat.nth_count hpgn
    rw [hcount_g n] at hh
    exact hh
  have ha_eq : P16330359962956828260.a n = g n := by
    simp only [P16330359962956828260.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
    show Nat.nth p n = g n
    exact hnth
  have hfloor : ⌊((n : ℚ) - 3) / 5⌋ = (((n + 2) / 5 : ℕ) : ℤ) - 1 := by
    obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 5 ∧ n = 5 * k + r :=
      ⟨n / 5, n % 5, by omega, by omega⟩
    interval_cases r
    · have hd : (5 * k + 0 + 2) / 5 = k := by omega
      rw [hd, Int.floor_eq_iff]
      push_cast
      constructor <;> push_cast <;> linarith
    · have hd : (5 * k + 1 + 2) / 5 = k := by omega
      rw [hd, Int.floor_eq_iff]
      push_cast
      constructor <;> push_cast <;> linarith
    · have hd : (5 * k + 2 + 2) / 5 = k := by omega
      rw [hd, Int.floor_eq_iff]
      push_cast
      constructor <;> push_cast <;> linarith
    · have hd : (5 * k + 3 + 2) / 5 = k + 1 := by omega
      rw [hd, Int.floor_eq_iff]
      push_cast
      constructor <;> push_cast <;> linarith
    · have hd : (5 * k + 4 + 2) / 5 = k + 1 := by omega
      rw [hd, Int.floor_eq_iff]
      push_cast
      constructor <;> push_cast <;> linarith
  rw [ha_eq]
  simp only [A047263, A047263.P10177617567604490545.a,
    SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  push_cast
  rw [hfloor]
  simp only [hgdef]
  push_cast
  ring
