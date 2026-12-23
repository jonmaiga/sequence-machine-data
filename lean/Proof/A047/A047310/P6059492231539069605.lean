import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∪[A016993(n), A047308(n+1)]` -/
theorem A047310.P6059492231539069605.correct : A047310.P6059492231539069605.Spec := by
  classical
  intro n
  simp only [P6059492231539069605.a, A047310, A047310.P10678796183830068591.a,
    SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq, Nat.add_sub_cancel]
  set p : ℕ → Prop := fun x => (∃ j, P6059492231539069605.f1 j = (x : ℤ)) ∨
    ∃ j, P6059492231539069605.f2 j = (x : ℤ) with hpdef
  have hf1 : ∀ j, P6059492231539069605.f1 j = (((7 * j + 1 : ℕ)) : ℤ) := by
    intro j
    simp [P6059492231539069605.f1, A016993, A016993.P16783903167149097063.a]
  have hceil : ∀ j : ℕ, ⌈(j : ℚ) / 5⌉ = (((j + 4) / 5 : ℕ) : ℤ) := by
    intro j
    set q := (j + 4) / 5 with hqdef
    have h1 : j ≤ 5 * q := by omega
    have h2 : 5 * q < j + 5 := by omega
    have h1Q : (j : ℚ) ≤ 5 * (q : ℚ) := by exact_mod_cast h1
    have h2Q : (5 : ℚ) * (q : ℚ) < (j : ℚ) + 5 := by exact_mod_cast h2
    rw [Int.ceil_eq_iff]
    simp only [Int.cast_natCast]
    constructor
    · rw [lt_div_iff₀ (by norm_num : (0 : ℚ) < 5)]
      linarith
    · rw [div_le_iff₀ (by norm_num : (0 : ℚ) < 5)]
      linarith
  have hf2 : ∀ j, P6059492231539069605.f2 j = (((j + 2 * ((j + 4) / 5) : ℕ)) : ℤ) := by
    intro j
    have hfj : P6059492231539069605.f2 j = 2 * ⌈(j : ℚ) / 5⌉ + (j : ℤ) := by
      simp [P6059492231539069605.f2, A047308, A047308.P17500574212671478449.a]
    rw [hfj, hceil j]
    push_cast
    ring
  have hp_iff : ∀ x, p x ↔ ∃ m, m + (m + 4) / 6 = x := by
    intro x
    constructor
    · intro hx
      simp only [hpdef] at hx
      rcases hx with ⟨j, hj⟩ | ⟨j, hj⟩
      · rw [hf1 j] at hj
        have hnat : 7 * j + 1 = x := by exact_mod_cast hj
        refine ⟨6 * j + 1, ?_⟩
        omega
      · rw [hf2 j] at hj
        have hnat : j + 2 * ((j + 4) / 5) = x := by exact_mod_cast hj
        refine ⟨j + (j + 4) / 5, ?_⟩
        omega
    · rintro ⟨m, rfl⟩
      obtain ⟨k, r, rfl, hr⟩ : ∃ k r, m = 6 * k + r ∧ r < 6 :=
        ⟨m / 6, m % 6, by omega, by omega⟩
      interval_cases r
      · simp only [hpdef]
        right
        refine ⟨5 * k, ?_⟩
        rw [hf2]
        norm_cast
        omega
      · simp only [hpdef]
        left
        refine ⟨k, ?_⟩
        rw [hf1]
        norm_cast
        omega
      · simp only [hpdef]
        right
        refine ⟨5 * k + 1, ?_⟩
        rw [hf2]
        norm_cast
        omega
      · simp only [hpdef]
        right
        refine ⟨5 * k + 2, ?_⟩
        rw [hf2]
        norm_cast
        omega
      · simp only [hpdef]
        right
        refine ⟨5 * k + 3, ?_⟩
        rw [hf2]
        norm_cast
        omega
      · simp only [hpdef]
        right
        refine ⟨5 * k + 4, ?_⟩
        rw [hf2]
        norm_cast
        omega
  have hgmono : StrictMono (fun m : ℕ => m + (m + 4) / 6) := by
    intro a b hab
    show a + (a + 4) / 6 < b + (b + 4) / 6
    omega
  have hcount : Nat.count p (n + (n + 4) / 6) = n := by
    rw [Nat.count_eq_card_filter_range]
    have hfilter : Finset.filter p (Finset.range (n + (n + 4) / 6)) =
        (Finset.range n).image (fun m : ℕ => m + (m + 4) / 6) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hxlt, hxP⟩
        obtain ⟨m, hm⟩ := (hp_iff x).mp hxP
        refine ⟨m, ?_, hm⟩
        by_contra hge
        have hnm : n ≤ m := by omega
        have hle : n + (n + 4) / 6 ≤ m + (m + 4) / 6 := hgmono.monotone hnm
        rw [hm] at hle
        omega
      · rintro ⟨m, hmn, rfl⟩
        constructor
        · exact hgmono hmn
        · exact (hp_iff _).mpr ⟨m, rfl⟩
    rw [hfilter, Finset.card_image_of_injective _ hgmono.injective, Finset.card_range]
  have hpgn : p (n + (n + 4) / 6) := (hp_iff _).mpr ⟨n, rfl⟩
  have hnth : Nat.nth p n = n + (n + 4) / 6 := by
    have h := Nat.nth_count hpgn
    rw [hcount] at h
    exact h
  have hfloor : ⌊((n : ℤ) - 2 : ℚ) / 6⌋ = (((n + 4) / 6 : ℕ) : ℤ) - 1 := by
    set q := (n + 4) / 6 with hqdef
    have h1 : 6 * q ≤ n + 4 := by omega
    have h2 : n < 6 * q + 2 := by omega
    have h1Q : (6 : ℚ) * (q : ℚ) ≤ (n : ℚ) + 4 := by exact_mod_cast h1
    have h2Q : (n : ℚ) < 6 * (q : ℚ) + 2 := by exact_mod_cast h2
    rw [Int.floor_eq_iff]
    simp only [Int.cast_natCast, Int.cast_sub, Int.cast_one]
    constructor
    · rw [le_div_iff₀ (by norm_num : (0 : ℚ) < 6)]
      linarith
    · rw [div_lt_iff₀ (by norm_num : (0 : ℚ) < 6)]
      linarith
  rw [hnth, hfloor]
  push_cast
  ring
