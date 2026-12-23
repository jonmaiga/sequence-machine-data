import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[A047375(n+1)]` -/
theorem A047286.P14775522040598980236.correct : A047286.P14775522040598980236.Spec := by
  classical
  intro n
  set B : ℕ → ℤ := A047375.P15012479228159849092.a with hBdef
  set C : ℕ → ℤ := A047286.P1797588909138045173.a with hCdef
  set g : ℕ → ℕ := (fun n => 7 * (n / 4) + (if n % 4 = 1 then 2 else if n % 4 = 2 then 3 else if n % 4 = 3 then 6 else 1)) with hgdef
  have hB0 : B 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([(0 : ℤ), 4, 5, 7]) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (show (0 : ℕ) < ([(0 : ℤ), 4, 5, 7].length) by decide)
    simpa [hBdef, A047375.P15012479228159849092.a] using h
  have hB1 : B 1 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([(0 : ℤ), 4, 5, 7]) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (show (1 : ℕ) < ([(0 : ℤ), 4, 5, 7].length) by decide)
    simpa [hBdef, A047375.P15012479228159849092.a] using h
  have hB2 : B 2 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([(0 : ℤ), 4, 5, 7]) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (show (2 : ℕ) < ([(0 : ℤ), 4, 5, 7].length) by decide)
    simpa [hBdef, A047375.P15012479228159849092.a] using h
  have hB3 : B 3 = 7 := by
    have h := SequenceMachineLib.rec_of_lt ([(0 : ℤ), 4, 5, 7]) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (show (3 : ℕ) < ([(0 : ℤ), 4, 5, 7].length) by decide)
    simpa [hBdef, A047375.P15012479228159849092.a] using h
  have hC0 : C 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([(1 : ℤ), 2, 3, 6, 8]) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (show (0 : ℕ) < ([(1 : ℤ), 2, 3, 6, 8].length) by decide)
    simpa [hCdef, A047286.P1797588909138045173.a] using h
  have hC1 : C 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([(1 : ℤ), 2, 3, 6, 8]) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (show (1 : ℕ) < ([(1 : ℤ), 2, 3, 6, 8].length) by decide)
    simpa [hCdef, A047286.P1797588909138045173.a] using h
  have hC2 : C 2 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([(1 : ℤ), 2, 3, 6, 8]) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (show (2 : ℕ) < ([(1 : ℤ), 2, 3, 6, 8].length) by decide)
    simpa [hCdef, A047286.P1797588909138045173.a] using h
  have hC3 : C 3 = 6 := by
    have h := SequenceMachineLib.rec_of_lt ([(1 : ℤ), 2, 3, 6, 8]) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (show (3 : ℕ) < ([(1 : ℤ), 2, 3, 6, 8].length) by decide)
    simpa [hCdef, A047286.P1797588909138045173.a] using h
  have hC4 : C 4 = 8 := by
    have h := SequenceMachineLib.rec_of_lt ([(1 : ℤ), 2, 3, 6, 8]) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (show (4 : ℕ) < ([(1 : ℤ), 2, 3, 6, 8].length) by decide)
    simpa [hCdef, A047286.P1797588909138045173.a] using h
  have hBrec : ∀ n : ℕ, 4 ≤ n → B n = B (n - 1) + B (n - 3) - B (n - 4) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le [(0 : ℤ), (4 : ℤ), (5 : ℤ), (7 : ℤ)] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) hn
    simp [show n - 1 < n by omega, show n - 3 < n by omega, show n - 4 < n by omega] at h
    exact h
  have hCrec : ∀ n : ℕ, 5 ≤ n → C n = C (n - 1) + C (n - 4) - C (n - 5) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le [(1 : ℤ), (2 : ℤ), (3 : ℤ), (6 : ℤ), (8 : ℤ)] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) hn
    simp [show n - 1 < n by omega, show n - 4 < n by omega, show n - 5 < n by omega] at h
    exact h
  have hBform : ∀ n : ℕ, B n = 7 * ((n / 3 : ℕ) : ℤ) + (if n % 3 = 1 then (4 : ℤ) else if n % 3 = 2 then (5 : ℤ) else 0) := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n IH
    by_cases hn : n < 4
    · have hn' : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
      rcases hn' with rfl | rfl | rfl | rfl
      · simp [hB0]
      · simp [hB1]
      · simp [hB2]
      · simp [hB3]
    · have hn4 : 4 ≤ n := by omega
      rw [hBrec n hn4, IH (n - 1) (by omega), IH (n - 3) (by omega), IH (n - 4) (by omega)]
      omega
  have hCform : ∀ n : ℕ, C n = 7 * ((n / 4 : ℕ) : ℤ) + (if n % 4 = 1 then (2 : ℤ) else if n % 4 = 2 then (3 : ℤ) else if n % 4 = 3 then (6 : ℤ) else 1) := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n IH
    by_cases hn : n < 5
    · have hn' : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
      rcases hn' with rfl | rfl | rfl | rfl | rfl
      · simp [hC0]
      · simp [hC1]
      · simp [hC2]
      · simp [hC3]
      · simp [hC4]
    · have hn5 : 5 ≤ n := by omega
      rw [hCrec n hn5, IH (n - 1) (by omega), IH (n - 4) (by omega), IH (n - 5) (by omega)]
      omega
  have hf1 : ∀ j : ℕ, A047286.P14775522040598980236.f1 j = B j := by
    intro j
    simp [A047286.P14775522040598980236.f1, A047375, hBdef, SequenceMachineLib.memo_apply]
  have hp_iff : ∀ x : ℕ, (∀ j, A047286.P14775522040598980236.f1 j ≠ (x : ℤ)) ↔ x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 6 := by
    intro x
    constructor
    · intro hx
      have hres : x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4 ∨ x % 7 = 5 ∨ x % 7 = 6 := by omega
      rcases hres with hm | hm | hm | hm | hm | hm | hm
      · exfalso
        apply hx (3 * (x / 7))
        rw [hf1, hBform]
        have e1 : (3 * (x / 7)) % 3 = 0 := by omega
        have e2 : (3 * (x / 7)) / 3 = x / 7 := by omega
        have ex : x = 7 * (x / 7) := by omega
        simp [e1, e2]
        omega
      · exact Or.inl hm
      · exact Or.inr (Or.inl hm)
      · exact Or.inr (Or.inr (Or.inl hm))
      · exfalso
        apply hx (3 * (x / 7) + 1)
        rw [hf1, hBform]
        have e1 : (3 * (x / 7) + 1) % 3 = 1 := by omega
        have e2 : (3 * (x / 7) + 1) / 3 = x / 7 := by omega
        have ex : x = 7 * (x / 7) + 4 := by omega
        simp [e1, e2]
        omega
      · exfalso
        apply hx (3 * (x / 7) + 2)
        rw [hf1, hBform]
        have e1 : (3 * (x / 7) + 2) % 3 = 2 := by omega
        have e2 : (3 * (x / 7) + 2) / 3 = x / 7 := by omega
        have ex : x = 7 * (x / 7) + 5 := by omega
        simp [e1, e2]
        omega
      · exact Or.inr (Or.inr (Or.inr hm))
    · intro hres j hj
      rw [hf1, hBform] at hj
      have hm : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
      rcases hm with hm | hm | hm
      · simp [hm] at hj
        have ex : x = 7 * (j / 3) := by omega
        have ex7 : x % 7 = 0 := by omega
        rcases hres with h | h | h | h <;> omega
      · simp [hm] at hj
        have ex : x = 7 * (j / 3) + 4 := by omega
        have ex7 : x % 7 = 4 := by omega
        rcases hres with h | h | h | h <;> omega
      · simp [hm] at hj
        have ex : x = 7 * (j / 3) + 5 := by omega
        have ex7 : x % 7 = 5 := by omega
        rcases hres with h | h | h | h <;> omega
  have hgC : ∀ n : ℕ, ((g n : ℕ) : ℤ) = C n := by
    intro n
    rw [hCform n]
    simp [hgdef]
  have hg_mem : ∀ n : ℕ, ∀ j, A047286.P14775522040598980236.f1 j ≠ ((g n : ℕ) : ℤ) := by
    intro n
    apply (hp_iff (g n)).mpr
    have hm : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases hm with hm | hm | hm | hm
    · have e : g n = 7 * (n / 4) + 1 := by simp [hgdef, hm]
      omega
    · have e : g n = 7 * (n / 4) + 2 := by simp [hgdef, hm]
      omega
    · have e : g n = 7 * (n / 4) + 3 := by simp [hgdef, hm]
      omega
    · have e : g n = 7 * (n / 4) + 6 := by simp [hgdef, hm]
      omega
  have hg_range : Set.range g = {x : ℕ | ∀ j, A047286.P14775522040598980236.f1 j ≠ (x : ℤ)} := by
    ext x
    constructor
    · rintro ⟨n, rfl⟩
      exact hg_mem n
    · intro hx
      have hres := (hp_iff x).mp hx
      rcases hres with hm | hm | hm | hm
      · use 4 * (x / 7)
        have e1 : (4 * (x / 7)) / 4 = x / 7 := by omega
        have e2 : (4 * (x / 7)) % 4 = 0 := by omega
        have eg : g (4 * (x / 7)) = 7 * (x / 7) + 1 := by simp [hgdef, e1, e2]
        have ex : x = 7 * (x / 7) + 1 := by omega
        rw [eg, ← ex]
      · use 4 * (x / 7) + 1
        have e1 : (4 * (x / 7) + 1) / 4 = x / 7 := by omega
        have e2 : (4 * (x / 7) + 1) % 4 = 1 := by omega
        have eg : g (4 * (x / 7) + 1) = 7 * (x / 7) + 2 := by simp [hgdef, e1, e2]
        have ex : x = 7 * (x / 7) + 2 := by omega
        rw [eg, ← ex]
      · use 4 * (x / 7) + 2
        have e1 : (4 * (x / 7) + 2) / 4 = x / 7 := by omega
        have e2 : (4 * (x / 7) + 2) % 4 = 2 := by omega
        have eg : g (4 * (x / 7) + 2) = 7 * (x / 7) + 3 := by simp [hgdef, e1, e2]
        have ex : x = 7 * (x / 7) + 3 := by omega
        rw [eg, ← ex]
      · use 4 * (x / 7) + 3
        have e1 : (4 * (x / 7) + 3) / 4 = x / 7 := by omega
        have e2 : (4 * (x / 7) + 3) % 4 = 3 := by omega
        have eg : g (4 * (x / 7) + 3) = 7 * (x / 7) + 6 := by simp [hgdef, e1, e2]
        have ex : x = 7 * (x / 7) + 6 := by omega
        rw [eg, ← ex]
  have hg_mono : StrictMono g := by
    intro a b hab
    have ha : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
    have hb : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
    rcases ha with ha | ha | ha | ha <;> rcases hb with hb | hb | hb | hb <;> simp [hgdef, ha, hb] <;> omega
  have hpinf : ({x : ℕ | ∀ j, A047286.P14775522040598980236.f1 j ≠ (x : ℤ)} : Set ℕ).Infinite := by
    rw [← hg_range]
    exact Set.infinite_of_injective_forall_mem hg_mono.injective (fun n => ⟨n, rfl⟩)
  have hf_mono : StrictMono (Nat.nth (fun x : ℕ => ∀ j, A047286.P14775522040598980236.f1 j ≠ (x : ℤ))) := by
    first
      | exact Nat.nth_strictMono hpinf
      | exact Nat.nth_strictMono_of_infinite hpinf
      | exact Nat.strictMono_nth_of_infinite hpinf
      | exact Nat.strictMono_nth hpinf
      | exact Nat.nth_strictMono (Set.infinite_coe_iff.mpr hpinf)
      | exact Nat.nth_strictMono_of_infinite (Set.infinite_coe_iff.mpr hpinf)
      | exact Nat.strictMono_nth_of_infinite (Set.infinite_coe_iff.mpr hpinf)
      | exact Nat.nth_strictMono (Set.infinite_coe_iff.mp hpinf)
      | exact Nat.nth_strictMono_of_infinite (Set.infinite_coe_iff.mp hpinf)
  have hf_range : Set.range (Nat.nth (fun x : ℕ => ∀ j, A047286.P14775522040598980236.f1 j ≠ (x : ℤ))) = {x : ℕ | ∀ j, A047286.P14775522040598980236.f1 j ≠ (x : ℤ)} := by
    first
      | exact Nat.range_nth hpinf
      | exact Nat.range_nth_of_infinite hpinf
      | exact Nat.range_nth (Set.infinite_coe_iff.mpr hpinf)
      | exact Nat.range_nth_of_infinite (Set.infinite_coe_iff.mpr hpinf)
      | exact Nat.range_nth (Set.infinite_coe_iff.mp hpinf)
      | exact Nat.range_nth_of_infinite (Set.infinite_coe_iff.mp hpinf)
  have hf_mem : ∀ n : ℕ, ∀ j, A047286.P14775522040598980236.f1 j ≠ ((Nat.nth (fun x : ℕ => ∀ j, A047286.P14775522040598980236.f1 j ≠ (x : ℤ)) n : ℕ) : ℤ) := by
    intro n
    have hmem : Nat.nth (fun x : ℕ => ∀ j, A047286.P14775522040598980236.f1 j ≠ (x : ℤ)) n ∈ {x : ℕ | ∀ j, A047286.P14775522040598980236.f1 j ≠ (x : ℤ)} := by
      rw [← hf_range]
      exact ⟨n, rfl⟩
    exact hmem
  have hnth_eq : ∀ n : ℕ, Nat.nth (fun x : ℕ => ∀ j, A047286.P14775522040598980236.f1 j ≠ (x : ℤ)) n = g n := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n IH
    obtain ⟨m, hm⟩ : ∃ m, g m = Nat.nth (fun x : ℕ => ∀ j, A047286.P14775522040598980236.f1 j ≠ (x : ℤ)) n := by
      have hmem : Nat.nth (fun x : ℕ => ∀ j, A047286.P14775522040598980236.f1 j ≠ (x : ℤ)) n ∈ Set.range g := by
        rw [hg_range]
        exact hf_mem n
      exact hmem
    obtain ⟨k, hk⟩ : ∃ k, Nat.nth (fun x : ℕ => ∀ j, A047286.P14775522040598980236.f1 j ≠ (x : ℤ)) k = g n := by
      have hmem : g n ∈ Set.range (Nat.nth (fun x : ℕ => ∀ j, A047286.P14775522040598980236.f1 j ≠ (x : ℤ))) := by
        rw [hf_range]
        exact hg_mem n
      exact hmem
    rcases lt_trichotomy (Nat.nth (fun x : ℕ => ∀ j, A047286.P14775522040598980236.f1 j ≠ (x : ℤ)) n) (g n) with hlt | heq | hgt
    · exfalso
      have hmn : m < n := by
        by_contra hcon
        have hle : g n ≤ g m := hg_mono.monotone (show n ≤ m by omega)
        rw [hm] at hle
        omega
      have ih := IH m hmn
      have hEq : Nat.nth (fun x : ℕ => ∀ j, A047286.P14775522040598980236.f1 j ≠ (x : ℤ)) m = Nat.nth (fun x : ℕ => ∀ j, A047286.P14775522040598980236.f1 j ≠ (x : ℤ)) n := by
        rw [ih, hm]
      have hmn_eq : m = n := hf_mono.injective hEq
      subst hmn_eq
      omega
    · exact heq
    · exfalso
      have hkn : k < n := by
        by_contra hcon
        have hle : Nat.nth (fun x : ℕ => ∀ j, A047286.P14775522040598980236.f1 j ≠ (x : ℤ)) n ≤ Nat.nth (fun x : ℕ => ∀ j, A047286.P14775522040598980236.f1 j ≠ (x : ℤ)) k := hf_mono.monotone (show n ≤ k by omega)
        rw [hk] at hle
        omega
      have ih := IH k hkn
      have hEq : g k = g n := by
        rw [← ih]
        exact hk
      have hkn_eq : k = n := hg_mono.injective hEq
      subst hkn_eq
      omega
  have ha_eq : A047286.P14775522040598980236.a n = g n := by
    simp only [A047286.P14775522040598980236.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    exact hnth_eq n
  rw [ha_eq, hgC n]
  simp [A047286, ← hCdef]
