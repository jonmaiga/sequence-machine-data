import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∪[A047288(n+1), A017041(n)]` -/
theorem A047311.P6359239047872728719.correct : A047311.P6359239047872728719.Spec := by
  classical
  intro n
  set g : ℕ → ℕ := fun m => 7 * (m / 3) + 4 + m % 3 with hgdef
  have hB0 : A047288.P5430313875407042524.a 0 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([4] : List ℤ)
      (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 4) (n := 0) (by norm_num)
    simpa [A047288.P5430313875407042524.a] using h
  have hBrec : ∀ k, 1 ≤ k → A047288.P5430313875407042524.a k =
      (7 * ((k : ℤ) + 1)) - A047288.P5430313875407042524.a (k - 1) - 4 := by
    intro k hk
    have hk1 : k - 1 < k := by omega
    simp only [A047288.P5430313875407042524.a]
    rw [SequenceMachineLib.rec_of_le ([4] : List ℤ)
      (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 4) (n := k) (by simpa using hk)]
    simp [hk1]
  have hBpair : ∀ m, A047288.P5430313875407042524.a (2 * m) = 7 * (m : ℤ) + 4 ∧
      A047288.P5430313875407042524.a (2 * m + 1) = 7 * (m : ℤ) + 6 := by
    intro m
    induction m with
    | zero =>
      constructor
      · simpa using hB0
      · have h1 := hBrec 1 (by norm_num)
        simpa [hB0] using h1
    | succ m ih =>
      obtain ⟨ih0, ih1⟩ := ih
      have hr0 := hBrec (2 * (m + 1)) (by omega)
      rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega] at hr0
      have hr1 := hBrec (2 * (m + 1) + 1) (by omega)
      rw [show 2 * (m + 1) + 1 - 1 = 2 * (m + 1) by omega] at hr1
      constructor
      · rw [hr0, ih1]; push_cast; ring
      · rw [hr1, hr0, ih1]; push_cast; ring
  have hC0 : A047311.P14346593823484831739.a 0 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([4, 5, 6, 11] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by norm_num)
    simpa [A047311.P14346593823484831739.a] using h
  have hC1 : A047311.P14346593823484831739.a 1 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([4, 5, 6, 11] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by norm_num)
    simpa [A047311.P14346593823484831739.a] using h
  have hC2 : A047311.P14346593823484831739.a 2 = 6 := by
    have h := SequenceMachineLib.rec_of_lt ([4, 5, 6, 11] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by norm_num)
    simpa [A047311.P14346593823484831739.a] using h
  have hC3 : A047311.P14346593823484831739.a 3 = 11 := by
    have h := SequenceMachineLib.rec_of_lt ([4, 5, 6, 11] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by norm_num)
    simpa [A047311.P14346593823484831739.a] using h
  have hCrec : ∀ k, 4 ≤ k → A047311.P14346593823484831739.a k =
      A047311.P14346593823484831739.a (k - 1) +
        A047311.P14346593823484831739.a (k - 3) -
        A047311.P14346593823484831739.a (k - 4) := by
    intro k hk
    simp only [A047311.P14346593823484831739.a]
    rw [SequenceMachineLib.rec_of_le ([4, 5, 6, 11] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := k) (by simpa using hk)]
    simp [show k - 1 < k by omega, show k - 3 < k by omega, show k - 4 < k by omega]
  have hC : ∀ k, A047311.P14346593823484831739.a k = ((g k : ℕ) : ℤ) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 4
      · interval_cases k <;> simp [hgdef, hC0, hC1, hC2, hC3]
      · have hk4 : 4 ≤ k := by omega
        rw [hCrec k hk4, ih (k - 1) (by omega), ih (k - 3) (by omega), ih (k - 4) (by omega)]
        have hnat : g k + g (k - 4) = g (k - 1) + g (k - 3) := by
          simp only [hgdef]
          omega
        have hcast : ((g k : ℕ) : ℤ) + ((g (k - 4) : ℕ) : ℤ) =
            ((g (k - 1) : ℕ) : ℤ) + ((g (k - 3) : ℕ) : ℤ) := by exact_mod_cast hnat
        omega
  have hf1B : ∀ j, P6359239047872728719.f1 j =
      A047288.P5430313875407042524.a j := by
    intro j
    simp [P6359239047872728719.f1, A047288]
  have hf1even : ∀ m, P6359239047872728719.f1 (2 * m) = 7 * (m : ℤ) + 4 := by
    intro m
    rw [hf1B]
    exact (hBpair m).1
  have hf1odd : ∀ m, P6359239047872728719.f1 (2 * m + 1) = 7 * (m : ℤ) + 6 := by
    intro m
    rw [hf1B]
    exact (hBpair m).2
  have hf2 : ∀ j, P6359239047872728719.f2 j = ((7 * j + 5 : ℕ) : ℤ) := by
    intro j
    simp [P6359239047872728719.f2, A017041, A017041.P2403978402019689245.a]
  simp only [P6359239047872728719.a, SequenceMachineLib.memo_apply,
    SequenceMachineLib.nth_eq, A047311, Nat.add_sub_cancel]
  set p : ℕ → Prop := fun x => (∃ j, P6359239047872728719.f1 j = (x : ℤ)) ∨
    ∃ j, P6359239047872728719.f2 j = (x : ℤ) with hpdef
  have hp_iff : ∀ x, p x ↔ ∃ m, g m = x := by
    intro x
    constructor
    · intro hx
      simp only [hpdef] at hx
      rcases hx with ⟨j, hj⟩ | ⟨j, hj⟩
      · obtain ⟨m, rfl | rfl⟩ : ∃ m, j = 2 * m ∨ j = 2 * m + 1 := ⟨j / 2, by omega⟩
        · have hnat : 7 * m + 4 = x := by
            have h2 : (7 * (m : ℤ) + 4) = (x : ℤ) := by
              rw [← hf1even m]; exact hj
            omega
          refine ⟨3 * m, ?_⟩
          simp only [hgdef]
          omega
        · have hnat : 7 * m + 6 = x := by
            have h2 : (7 * (m : ℤ) + 6) = (x : ℤ) := by
              rw [← hf1odd m]; exact hj
            omega
          refine ⟨3 * m + 2, ?_⟩
          simp only [hgdef]
          omega
      · have hnat : 7 * j + 5 = x := by
          have h2 : ((7 * j + 5 : ℕ) : ℤ) = (x : ℤ) := by
            rw [← hf2 j]; exact hj
          omega
        refine ⟨3 * j + 1, ?_⟩
        simp only [hgdef]
        omega
    · rintro ⟨m, rfl⟩
      obtain ⟨q, rfl | rfl | rfl⟩ :
          ∃ q, m = 3 * q ∨ m = 3 * q + 1 ∨ m = 3 * q + 2 := ⟨m / 3, by omega⟩
      · have hg_eq : g (3 * q) = 7 * q + 4 := by
          simp only [hgdef]; omega
        simp only [hpdef]
        left
        refine ⟨2 * q, ?_⟩
        rw [hf1even q, hg_eq]; push_cast; ring
      · have hg_eq : g (3 * q + 1) = 7 * q + 5 := by
          simp only [hgdef]; omega
        simp only [hpdef]
        right
        refine ⟨q, ?_⟩
        rw [hf2 q, hg_eq]
      · have hg_eq : g (3 * q + 2) = 7 * q + 6 := by
          simp only [hgdef]; omega
        simp only [hpdef]
        left
        refine ⟨2 * q + 1, ?_⟩
        rw [hf1odd q, hg_eq]; push_cast; ring
  have hgmono : StrictMono g := by
    intro a b hab
    simp only [hgdef]
    omega
  have hcount : Nat.count p (g n) = n := by
    rw [Nat.count_eq_card_filter_range]
    have hfilter : Finset.filter p (Finset.range (g n)) =
        (Finset.range n).image g := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hxlt, hxP⟩
        obtain ⟨m, hm⟩ := (hp_iff x).mp hxP
        refine ⟨m, ?_, hm⟩
        by_contra hge
        have hnm : n ≤ m := by omega
        have hle : g n ≤ g m := hgmono.monotone hnm
        rw [hm] at hle
        omega
      · rintro ⟨m, hmn, rfl⟩
        constructor
        · exact hgmono hmn
        · exact (hp_iff _).mpr ⟨m, rfl⟩
    rw [hfilter, Finset.card_image_of_injective _ hgmono.injective, Finset.card_range]
  have hpgn : p (g n) := (hp_iff _).mpr ⟨n, rfl⟩
  have hnth : Nat.nth p n = g n := by
    have h := Nat.nth_count hpgn
    rw [hcount] at h
    exact h
  rw [hnth, hC n]
