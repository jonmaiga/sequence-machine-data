import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∪[A047374(n+1), A017053(n)]` -/
theorem A047311.P14450906946579061669.correct : A047311.P14450906946579061669.Spec := by
  classical
  have hnum0 : ([4, 1, 2] : List ℤ).getD 0 0 = 4 := by decide
  have hnum1 : ([4, 1, 2] : List ℤ).getD 1 0 = 1 := by decide
  have hnum2 : ([4, 1, 2] : List ℤ).getD 2 0 = 2 := by decide
  have hden1 : ([1, -1, -1, 1] : List ℤ).getD 1 0 = -1 := by decide
  have hden2 : ([1, -1, -1, 1] : List ℤ).getD 2 0 = -1 := by decide
  have hden3 : ([1, -1, -1, 1] : List ℤ).getD 3 0 = 1 := by decide
  have hf1 : ∀ j, P14450906946579061669.f1 j =
      SequenceMachineLib.ogf [4, 1, 2] [1, -1, -1, 1] j := by
    intro j
    simp [P14450906946579061669.f1, A047374, A047374.P4917687810506494208.a]
  have hf2 : ∀ j, P14450906946579061669.f2 j = ((7 * j + 6 : ℕ) : ℤ) := by
    intro j
    simp [P14450906946579061669.f2, A017053, A017053.P7458143650627556555.a]
  have htarg : ∀ n, A047311 (n + 1) =
      A047311.P14346593823484831739.a n := by
    intro n
    simp [A047311]
  have hB0 : A047311.P14346593823484831739.a 0 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([4, 5, 6, 11] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by decide)
    simpa [A047311.P14346593823484831739.a] using h
  have hB1 : A047311.P14346593823484831739.a 1 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([4, 5, 6, 11] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by decide)
    simpa [A047311.P14346593823484831739.a] using h
  have hB2 : A047311.P14346593823484831739.a 2 = 6 := by
    have h := SequenceMachineLib.rec_of_lt ([4, 5, 6, 11] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by decide)
    simpa [A047311.P14346593823484831739.a] using h
  have hB3 : A047311.P14346593823484831739.a 3 = 11 := by
    have h := SequenceMachineLib.rec_of_lt ([4, 5, 6, 11] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by decide)
    simpa [A047311.P14346593823484831739.a] using h
  have hBrec : ∀ n, 4 ≤ n → A047311.P14346593823484831739.a n =
      A047311.P14346593823484831739.a (n - 1) +
        A047311.P14346593823484831739.a (n - 3) -
        A047311.P14346593823484831739.a (n - 4) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le ([4, 5, 6, 11] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := n) (by simpa using hn)
    have c1 : n - 1 < n := by omega
    have c3 : n - 3 < n := by omega
    have c4 : n - 4 < n := by omega
    simp only [A047311.P14346593823484831739.a]
    rw [h]
    simp [c1, c3, c4]
  have hB4 : A047311.P14346593823484831739.a 4 = 12 := by
    have h := hBrec 4 (by norm_num)
    norm_num [hB0, hB1, hB3] at h
    exact h
  have hB5 : A047311.P14346593823484831739.a 5 = 13 := by
    have h := hBrec 5 (by norm_num)
    norm_num [hB1, hB2, hB4] at h
    exact h
  have hC0 : SequenceMachineLib.ogf [4, 1, 2] [1, -1, -1, 1] 0 = 4 := by
    simp [SequenceMachineLib.ogf_zero, hnum0]
  have hC1 : SequenceMachineLib.ogf [4, 1, 2] [1, -1, -1, 1] 1 = 5 := by
    have h := SequenceMachineLib.ogf_apply [4, 1, 2] [1, -1, -1, 1] 1
    norm_num [Finset.sum_range_succ, hnum1, hden1, hC0] at h
    exact h
  have hC2 : SequenceMachineLib.ogf [4, 1, 2] [1, -1, -1, 1] 2 = 11 := by
    have h := SequenceMachineLib.ogf_apply [4, 1, 2] [1, -1, -1, 1] 2
    norm_num [Finset.sum_range_succ, hnum2, hden1, hden2, hC0, hC1] at h
    exact h
  have hCrec : ∀ n, 3 ≤ n → SequenceMachineLib.ogf [4, 1, 2] [1, -1, -1, 1] n =
      SequenceMachineLib.ogf [4, 1, 2] [1, -1, -1, 1] (n - 1) +
        SequenceMachineLib.ogf [4, 1, 2] [1, -1, -1, 1] (n - 2) -
        SequenceMachineLib.ogf [4, 1, 2] [1, -1, -1, 1] (n - 3) := by
    intro n hn
    have h := SequenceMachineLib.ogf_eq_lags [4, 1, 2] [1, -1, -1, 1] n
      (by simpa using hn) (by simp; omega)
    simp [Finset.sum_range_succ, hden1, hden2, hden3] at h
    rw [h]
    ring
  have hC3 : SequenceMachineLib.ogf [4, 1, 2] [1, -1, -1, 1] 3 = 12 := by
    have h := hCrec 3 (by norm_num)
    norm_num [hC0, hC1, hC2] at h
    exact h
  have hCblock : ∀ k, SequenceMachineLib.ogf [4, 1, 2] [1, -1, -1, 1] (2 * k) =
        7 * (k : ℤ) + 4 ∧
      SequenceMachineLib.ogf [4, 1, 2] [1, -1, -1, 1] (2 * k + 1) =
        7 * (k : ℤ) + 5 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k IH =>
      have hkcases : k = 0 ∨ k = 1 ∨ ∃ j, k = j + 2 := by
        by_cases h0 : k = 0
        · exact Or.inl h0
        · by_cases h1 : k = 1
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr ⟨k - 2, by omega⟩)
      rcases hkcases with rfl | rfl | ⟨j, rfl⟩
      · refine ⟨?_, ?_⟩ <;> norm_num [hC0, hC1]
      · refine ⟨?_, ?_⟩ <;> norm_num [hC2, hC3]
      · obtain ⟨h1a, h1b⟩ := IH (j + 1) (by omega)
        obtain ⟨h0a, h0b⟩ := IH j (by omega)
        have e1 : SequenceMachineLib.ogf [4, 1, 2] [1, -1, -1, 1] (2 * (j + 2)) =
            SequenceMachineLib.ogf [4, 1, 2] [1, -1, -1, 1] (2 * (j + 1) + 1) +
              SequenceMachineLib.ogf [4, 1, 2] [1, -1, -1, 1] (2 * (j + 1)) -
              SequenceMachineLib.ogf [4, 1, 2] [1, -1, -1, 1] (2 * j + 1) := by
          have h := hCrec (2 * (j + 2)) (by omega)
          rw [show 2 * (j + 2) - 1 = 2 * (j + 1) + 1 by omega,
            show 2 * (j + 2) - 2 = 2 * (j + 1) by omega,
            show 2 * (j + 2) - 3 = 2 * j + 1 by omega] at h
          exact h
        have hfirst : SequenceMachineLib.ogf [4, 1, 2] [1, -1, -1, 1] (2 * (j + 2)) =
            7 * ((j + 2 : ℕ) : ℤ) + 4 := by
          rw [e1, h1b, h1a, h0b]
          push_cast
          ring
        have e2 : SequenceMachineLib.ogf [4, 1, 2] [1, -1, -1, 1] (2 * (j + 2) + 1) =
            SequenceMachineLib.ogf [4, 1, 2] [1, -1, -1, 1] (2 * (j + 2)) +
              SequenceMachineLib.ogf [4, 1, 2] [1, -1, -1, 1] (2 * (j + 1) + 1) -
              SequenceMachineLib.ogf [4, 1, 2] [1, -1, -1, 1] (2 * (j + 1)) := by
          have h := hCrec (2 * (j + 2) + 1) (by omega)
          rw [show 2 * (j + 2) + 1 - 1 = 2 * (j + 2) by omega,
            show 2 * (j + 2) + 1 - 2 = 2 * (j + 1) + 1 by omega,
            show 2 * (j + 2) + 1 - 3 = 2 * (j + 1) by omega] at h
          exact h
        refine ⟨hfirst, ?_⟩
        rw [e2, hfirst, h1b, h1a]
        push_cast
        ring
  have hBblock : ∀ k, A047311.P14346593823484831739.a (3 * k) = 7 * (k : ℤ) + 4 ∧
      A047311.P14346593823484831739.a (3 * k + 1) = 7 * (k : ℤ) + 5 ∧
      A047311.P14346593823484831739.a (3 * k + 2) = 7 * (k : ℤ) + 6 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k IH =>
      have hkcases : k = 0 ∨ k = 1 ∨ ∃ j, k = j + 2 := by
        by_cases h0 : k = 0
        · exact Or.inl h0
        · by_cases h1 : k = 1
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr ⟨k - 2, by omega⟩)
      rcases hkcases with rfl | rfl | ⟨j, rfl⟩
      · refine ⟨?_, ?_, ?_⟩ <;> norm_num [hB0, hB1, hB2]
      · refine ⟨?_, ?_, ?_⟩ <;> norm_num [hB3, hB4, hB5]
      · obtain ⟨h1a, h1b, h1c⟩ := IH (j + 1) (by omega)
        obtain ⟨h0a, h0b, h0c⟩ := IH j (by omega)
        have e1 : A047311.P14346593823484831739.a (3 * (j + 2)) =
            A047311.P14346593823484831739.a (3 * (j + 1) + 2) +
              A047311.P14346593823484831739.a (3 * (j + 1)) -
              A047311.P14346593823484831739.a (3 * j + 2) := by
          have h := hBrec (3 * (j + 2)) (by omega)
          rw [show 3 * (j + 2) - 1 = 3 * (j + 1) + 2 by omega,
            show 3 * (j + 2) - 3 = 3 * (j + 1) by omega,
            show 3 * (j + 2) - 4 = 3 * j + 2 by omega] at h
          exact h
        have hfirst : A047311.P14346593823484831739.a (3 * (j + 2)) =
            7 * ((j + 2 : ℕ) : ℤ) + 4 := by
          rw [e1, h1c, h1a, h0c]
          push_cast
          ring
        have e2 : A047311.P14346593823484831739.a (3 * (j + 2) + 1) =
            A047311.P14346593823484831739.a (3 * (j + 2)) +
              A047311.P14346593823484831739.a (3 * (j + 1) + 1) -
              A047311.P14346593823484831739.a (3 * (j + 1)) := by
          have h := hBrec (3 * (j + 2) + 1) (by omega)
          rw [show 3 * (j + 2) + 1 - 1 = 3 * (j + 2) by omega,
            show 3 * (j + 2) + 1 - 3 = 3 * (j + 1) + 1 by omega,
            show 3 * (j + 2) + 1 - 4 = 3 * (j + 1) by omega] at h
          exact h
        have hsecond : A047311.P14346593823484831739.a (3 * (j + 2) + 1) =
            7 * ((j + 2 : ℕ) : ℤ) + 5 := by
          rw [e2, hfirst, h1b, h1a]
          push_cast
          ring
        have e3 : A047311.P14346593823484831739.a (3 * (j + 2) + 2) =
            A047311.P14346593823484831739.a (3 * (j + 2) + 1) +
              A047311.P14346593823484831739.a (3 * (j + 1) + 2) -
              A047311.P14346593823484831739.a (3 * (j + 1) + 1) := by
          have h := hBrec (3 * (j + 2) + 2) (by omega)
          rw [show 3 * (j + 2) + 2 - 1 = 3 * (j + 2) + 1 by omega,
            show 3 * (j + 2) + 2 - 3 = 3 * (j + 1) + 2 by omega,
            show 3 * (j + 2) + 2 - 4 = 3 * (j + 1) + 1 by omega] at h
          exact h
        refine ⟨hfirst, hsecond, ?_⟩
        rw [e3, hsecond, h1c, h1b]
        push_cast
        ring
  have hBg : ∀ n, A047311.P14346593823484831739.a n =
      ((7 * (n / 3) + (n % 3) + 4 : ℕ) : ℤ) := by
    intro n
    obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 3 ∧ n = 3 * k + r :=
      ⟨n / 3, n % 3, Nat.mod_lt _ (by norm_num), by
        have h := Nat.div_add_mod n 3
        omega⟩
    interval_cases r
    · have hb := (hBblock k).1
      have e1 : (3 * k + 0) / 3 = k := by omega
      have e2 : (3 * k + 0) % 3 = 0 := by omega
      rw [e1, e2]
      simp only [add_zero]
      rw [hb]
      push_cast
      ring
    · have hb := (hBblock k).2.1
      have e1 : (3 * k + 1) / 3 = k := by omega
      have e2 : (3 * k + 1) % 3 = 1 := by omega
      rw [e1, e2, hb]
      push_cast
      ring
    · have hb := (hBblock k).2.2
      have e1 : (3 * k + 2) / 3 = k := by omega
      have e2 : (3 * k + 2) % 3 = 2 := by omega
      rw [e1, e2, hb]
      push_cast
      ring
  intro n
  simp only [P14450906946579061669.a, SequenceMachineLib.memo_apply,
    SequenceMachineLib.nth_eq]
  set p : ℕ → Prop := fun x => (∃ j, P14450906946579061669.f1 j = (x : ℤ)) ∨
    ∃ j, P14450906946579061669.f2 j = (x : ℤ) with hpdef
  have hp_iff : ∀ x, p x ↔ ∃ m, 7 * (m / 3) + (m % 3) + 4 = x := by
    intro x
    constructor
    · intro hx
      simp only [hpdef] at hx
      rcases hx with ⟨j, hj⟩ | ⟨j, hj⟩
      · rw [hf1 j] at hj
        obtain ⟨k, rfl | rfl⟩ : ∃ k, j = 2 * k ∨ j = 2 * k + 1 := ⟨j / 2, by omega⟩
        · have hc := (hCblock k).1
          have hxnat : x = 7 * k + 4 := by
            have hcast : (x : ℤ) = ((7 * k + 4 : ℕ) : ℤ) := by
              rw [← hj, hc]
              push_cast
              ring
            exact_mod_cast hcast
          refine ⟨3 * k, ?_⟩
          have e : 7 * ((3 * k) / 3) + ((3 * k) % 3) + 4 = 7 * k + 4 := by omega
          rw [e, hxnat]
        · have hc := (hCblock k).2
          have hxnat : x = 7 * k + 5 := by
            have hcast : (x : ℤ) = ((7 * k + 5 : ℕ) : ℤ) := by
              rw [← hj, hc]
              push_cast
              ring
            exact_mod_cast hcast
          refine ⟨3 * k + 1, ?_⟩
          have e : 7 * ((3 * k + 1) / 3) + ((3 * k + 1) % 3) + 4 = 7 * k + 5 := by omega
          rw [e, hxnat]
      · rw [hf2 j] at hj
        have hxnat : x = 7 * j + 6 := by exact_mod_cast hj.symm
        refine ⟨3 * j + 2, ?_⟩
        have e : 7 * ((3 * j + 2) / 3) + ((3 * j + 2) % 3) + 4 = 7 * j + 6 := by omega
        rw [e, hxnat]
    · rintro ⟨m, rfl⟩
      obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 3 ∧ m = 3 * k + r :=
        ⟨m / 3, m % 3, Nat.mod_lt _ (by norm_num), by
          have h := Nat.div_add_mod m 3
          omega⟩
      interval_cases r
      · simp only [hpdef]
        left
        refine ⟨2 * k, ?_⟩
        rw [hf1]
        have e : 7 * ((3 * k + 0) / 3) + ((3 * k + 0) % 3) + 4 = 7 * k + 4 := by omega
        rw [e, (hCblock k).1]
        push_cast
        ring
      · simp only [hpdef]
        left
        refine ⟨2 * k + 1, ?_⟩
        rw [hf1]
        have e : 7 * ((3 * k + 1) / 3) + ((3 * k + 1) % 3) + 4 = 7 * k + 5 := by omega
        rw [e, (hCblock k).2]
        push_cast
        ring
      · simp only [hpdef]
        right
        refine ⟨k, ?_⟩
        rw [hf2]
        have e : 7 * ((3 * k + 2) / 3) + ((3 * k + 2) % 3) + 4 = 7 * k + 6 := by omega
        rw [e]
  have hgmono : StrictMono (fun m : ℕ => 7 * (m / 3) + (m % 3) + 4) := by
    intro a b hab
    show 7 * (a / 3) + (a % 3) + 4 < 7 * (b / 3) + (b % 3) + 4
    omega
  have hcount : Nat.count p (7 * (n / 3) + (n % 3) + 4) = n := by
    rw [Nat.count_eq_card_filter_range]
    have hfilter : Finset.filter p (Finset.range (7 * (n / 3) + (n % 3) + 4)) =
        (Finset.range n).image (fun m : ℕ => 7 * (m / 3) + (m % 3) + 4) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hxlt, hxP⟩
        obtain ⟨m, hm⟩ := (hp_iff x).mp hxP
        refine ⟨m, ?_, hm⟩
        by_contra hge
        have hnm : n ≤ m := by omega
        have hle : 7 * (n / 3) + (n % 3) + 4 ≤ 7 * (m / 3) + (m % 3) + 4 :=
          hgmono.monotone hnm
        rw [hm] at hle
        omega
      · rintro ⟨m, hmn, rfl⟩
        constructor
        · exact hgmono hmn
        · exact (hp_iff _).mpr ⟨m, rfl⟩
    rw [hfilter, Finset.card_image_of_injective _ hgmono.injective, Finset.card_range]
  have hpgn : p (7 * (n / 3) + (n % 3) + 4) := (hp_iff _).mpr ⟨n, rfl⟩
  have hnth : Nat.nth p n = 7 * (n / 3) + (n % 3) + 4 := by
    have h := Nat.nth_count hpgn
    rw [hcount] at h
    exact h
  rw [hnth, htarg n, hBg n]
