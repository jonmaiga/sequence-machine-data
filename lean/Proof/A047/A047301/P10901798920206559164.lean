import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[A047345(n+1)+1]` -/
theorem A047301.P10901798920206559164.correct : A047301.P10901798920206559164.Spec := by
  classical
  have hf_even : ∀ m : ℕ, P10901798920206559164.f1 (2 * m) = 7 * (m : ℤ) + 1 := by
    intro m
    have hsub : 2 * m + 1 - 1 = 2 * m := by omega
    simp only [P10901798920206559164.f1, SequenceMachineLib.memo_apply, A047345,
      A047345.P6949138983340683766.a, SequenceMachineLib.memo_apply, hsub]
    have hceil : ⌈(7 * ((2 * m : ℕ) : ℚ)) / 2⌉ = 7 * (m : ℤ) := by
      rw [Int.ceil_eq_iff]
      push_cast
      constructor <;> linarith
    rw [hceil]
  have hf_odd : ∀ m : ℕ, P10901798920206559164.f1 (2 * m + 1) = 7 * (m : ℤ) + 5 := by
    intro m
    have hsub : 2 * m + 1 + 1 - 1 = 2 * m + 1 := by omega
    simp only [P10901798920206559164.f1, SequenceMachineLib.memo_apply, A047345,
      A047345.P6949138983340683766.a, SequenceMachineLib.memo_apply, hsub]
    have hceil : ⌈(7 * ((2 * m + 1 : ℕ) : ℚ)) / 2⌉ = 7 * (m : ℤ) + 4 := by
      rw [Int.ceil_eq_iff]
      push_cast
      constructor <;> linarith
    rw [hceil]
    ring
  have hp_iff : ∀ x : ℕ, (∀ j, P10901798920206559164.f1 j ≠ (x : ℤ)) ↔
      x % 7 = 0 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4 ∨ x % 7 = 6 := by
    intro x
    constructor
    · intro hx
      have hxlt : x % 7 < 7 := Nat.mod_lt x (by norm_num)
      have hcases : x % 7 = 1 ∨ x % 7 = 5 ∨ x % 7 = 0 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨
          x % 7 = 4 ∨ x % 7 = 6 := by omega
      rcases hcases with h | h | h | h | h | h | h
      · exfalso
        have hxeq : x = 7 * (x / 7) + 1 := by omega
        have hfx := hx (2 * (x / 7))
        rw [hf_even] at hfx
        omega
      · exfalso
        have hxeq : x = 7 * (x / 7) + 5 := by omega
        have hfx := hx (2 * (x / 7) + 1)
        rw [hf_odd] at hfx
        omega
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    · intro hxres j hj
      obtain ⟨m, hm | hm⟩ : ∃ m, j = 2 * m ∨ j = 2 * m + 1 := ⟨j / 2, by omega⟩
      · rw [hm, hf_even] at hj
        have hxnat : x = 7 * m + 1 := by omega
        have hxmod : x % 7 = 1 := by omega
        rcases hxres with h | h | h | h | h <;> omega
      · rw [hm, hf_odd] at hj
        have hxnat : x = 7 * m + 5 := by omega
        have hxmod : x % 7 = 5 := by omega
        rcases hxres with h | h | h | h | h <;> omega
  have hinf : {x : ℕ | ∀ j, P10901798920206559164.f1 j ≠ (x : ℤ)}.Infinite := by
    have hrange_inf : (Set.range fun m : ℕ => 7 * m).Infinite := by
      apply Set.infinite_range_of_injective
      intro a b h
      dsimp only at h
      omega
    have hsubset : Set.range (fun m : ℕ => 7 * m) ⊆
        {x : ℕ | ∀ j, P10901798920206559164.f1 j ≠ (x : ℤ)} := by
      intro x hx
      obtain ⟨m, rfl⟩ := hx
      show ∀ j, P10901798920206559164.f1 j ≠ ((7 * m : ℕ) : ℤ)
      rw [hp_iff]
      left
      omega
    exact hrange_inf.mono hsubset
  have hs_eq : ∀ n : ℕ, A047301 (n + 1) = (((14 * n + 7) / 10 : ℕ) : ℤ) := by
    intro n
    have hn1 : n + 1 - 1 = n := by omega
    simp only [A047301, A047301.P17165125313469114457.a,
      SequenceMachineLib.memo_apply, hn1]
    unfold SequenceMachineLib.roundAway
    rw [if_pos (by positivity)]
    set s := (14 * n + 7) / 10 with hsdef
    set r := (14 * n + 7) % 10 with hrdef
    have hdr : 14 * n + 7 = 10 * s + r := by
      rw [hsdef, hrdef]
      omega
    have hr10 : r < 10 := by
      rw [hrdef]
      exact Nat.mod_lt _ (by norm_num)
    have hr0q : (0 : ℚ) ≤ (r : ℚ) := by exact_mod_cast Nat.zero_le r
    have hr10q : (r : ℚ) < 10 := by exact_mod_cast hr10
    have hexpr : ((1 + 7 * (n : ℚ)) / 5 + 1 / 2) = (s : ℚ) + (r : ℚ) / 10 := by
      have hcast : ((14 * n + 7 : ℕ) : ℚ) = 10 * (s : ℚ) + (r : ℚ) := by
        exact_mod_cast hdr
      push_cast at hcast
      linarith
    rw [Int.floor_eq_iff]
    push_cast
    rw [hexpr]
    constructor <;> linarith
  have hc_succ_true : ∀ k : ℕ, (∀ j, P10901798920206559164.f1 j ≠ (k : ℤ)) →
      Nat.count (fun x : ℕ => ∀ j, P10901798920206559164.f1 j ≠ (x : ℤ)) (k + 1) =
        Nat.count (fun x : ℕ => ∀ j, P10901798920206559164.f1 j ≠ (x : ℤ)) k + 1 := by
    intro k hk
    rw [Nat.count_succ]
    simp [hk]
  have hc_succ_false : ∀ k : ℕ, ¬ (∀ j, P10901798920206559164.f1 j ≠ (k : ℤ)) →
      Nat.count (fun x : ℕ => ∀ j, P10901798920206559164.f1 j ≠ (x : ℤ)) (k + 1) =
        Nat.count (fun x : ℕ => ∀ j, P10901798920206559164.f1 j ≠ (x : ℤ)) k + 0 := by
    intro k hk
    rw [Nat.count_succ]
    simp [hk]
  have hc0 : Nat.count (fun x : ℕ => ∀ j, P10901798920206559164.f1 j ≠ (x : ℤ)) 0 = 0 := by
    simp
  have hc1 : Nat.count (fun x : ℕ => ∀ j, P10901798920206559164.f1 j ≠ (x : ℤ)) 1 = 1 := by
    have hp0 : ∀ j, P10901798920206559164.f1 j ≠ ((0 : ℕ) : ℤ) := (hp_iff 0).mpr (by decide)
    have e := hc_succ_true 0 hp0
    rw [hc0] at e
    exact e
  have hc2 : Nat.count (fun x : ℕ => ∀ j, P10901798920206559164.f1 j ≠ (x : ℤ)) 2 = 1 := by
    have hnp1 : ¬ (∀ j, P10901798920206559164.f1 j ≠ ((1 : ℕ) : ℤ)) :=
      fun h => absurd ((hp_iff 1).mp h) (by decide)
    have e := hc_succ_false 1 hnp1
    rw [hc1] at e
    exact e
  have hc3 : Nat.count (fun x : ℕ => ∀ j, P10901798920206559164.f1 j ≠ (x : ℤ)) 3 = 2 := by
    have hp2 : ∀ j, P10901798920206559164.f1 j ≠ ((2 : ℕ) : ℤ) := (hp_iff 2).mpr (by decide)
    have e := hc_succ_true 2 hp2
    rw [hc2] at e
    exact e
  have hc4 : Nat.count (fun x : ℕ => ∀ j, P10901798920206559164.f1 j ≠ (x : ℤ)) 4 = 3 := by
    have hp3 : ∀ j, P10901798920206559164.f1 j ≠ ((3 : ℕ) : ℤ) := (hp_iff 3).mpr (by decide)
    have e := hc_succ_true 3 hp3
    rw [hc3] at e
    exact e
  have hc5 : Nat.count (fun x : ℕ => ∀ j, P10901798920206559164.f1 j ≠ (x : ℤ)) 5 = 4 := by
    have hp4 : ∀ j, P10901798920206559164.f1 j ≠ ((4 : ℕ) : ℤ) := (hp_iff 4).mpr (by decide)
    have e := hc_succ_true 4 hp4
    rw [hc4] at e
    exact e
  have hc6 : Nat.count (fun x : ℕ => ∀ j, P10901798920206559164.f1 j ≠ (x : ℤ)) 6 = 4 := by
    have hnp5 : ¬ (∀ j, P10901798920206559164.f1 j ≠ ((5 : ℕ) : ℤ)) :=
      fun h => absurd ((hp_iff 5).mp h) (by decide)
    have e := hc_succ_false 5 hnp5
    rw [hc5] at e
    exact e
  have hc7 : Nat.count (fun x : ℕ => ∀ j, P10901798920206559164.f1 j ≠ (x : ℤ)) 7 = 5 := by
    have hp6 : ∀ j, P10901798920206559164.f1 j ≠ ((6 : ℕ) : ℤ) := (hp_iff 6).mpr (by decide)
    have e := hc_succ_true 6 hp6
    rw [hc6] at e
    exact e
  have hcount7 : ∀ m : ℕ,
      Nat.count (fun x : ℕ => ∀ j, P10901798920206559164.f1 j ≠ (x : ℤ)) (m + 7) =
        Nat.count (fun x : ℕ => ∀ j, P10901798920206559164.f1 j ≠ (x : ℤ)) m + 5 := by
    intro m
    induction m with
    | zero => simp [hc7, hc0]
    | succ m ih =>
      have hpm : (∀ j, P10901798920206559164.f1 j ≠ ((m + 7 : ℕ) : ℤ)) ↔
          ∀ j, P10901798920206559164.f1 j ≠ (m : ℤ) := by
        rw [hp_iff, hp_iff]
        have hmod : (m + 7) % 7 = m % 7 := by omega
        rw [hmod]
      by_cases hm : ∀ j, P10901798920206559164.f1 j ≠ (m : ℤ)
      · have hm7 : ∀ j, P10901798920206559164.f1 j ≠ ((m + 7 : ℕ) : ℤ) := hpm.mpr hm
        have e1 := hc_succ_true (m + 7) hm7
        have e2 := hc_succ_true m hm
        rw [show m + 1 + 7 = m + 7 + 1 by ring, e1, ih, e2]
      · have hm7 : ¬ (∀ j, P10901798920206559164.f1 j ≠ ((m + 7 : ℕ) : ℤ)) := fun h => hm (hpm.mp h)
        have e1 := hc_succ_false (m + 7) hm7
        have e2 := hc_succ_false m hm
        rw [show m + 1 + 7 = m + 7 + 1 by ring, e1, ih, e2]
  have hcount_period : ∀ q c : ℕ,
      Nat.count (fun x : ℕ => ∀ j, P10901798920206559164.f1 j ≠ (x : ℤ)) (7 * q + c) =
        5 * q + Nat.count (fun x : ℕ => ∀ j, P10901798920206559164.f1 j ≠ (x : ℤ)) c := by
    intro q c
    induction q with
    | zero => simp
    | succ q ih =>
      have harg : 7 * (q + 1) + c = (7 * q + c) + 7 := by ring
      rw [harg, hcount7, ih]
      ring
  have hsform : ∀ n : ℕ, (14 * n + 7) / 10 =
      7 * (n / 5) + (14 * (n % 5) + 7) / 10 := by
    intro n
    omega
  have hp_s : ∀ n : ℕ, ∀ j, P10901798920206559164.f1 j ≠ (((14 * n + 7) / 10 : ℕ) : ℤ) := by
    intro n
    rw [hp_iff]
    have hrlt : n % 5 < 5 := Nat.mod_lt n (by norm_num)
    have hcases : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
    rcases hcases with hr | hr | hr | hr | hr <;> rw [hsform n, hr] <;> omega
  have hcount_s : ∀ n : ℕ,
      Nat.count (fun x : ℕ => ∀ j, P10901798920206559164.f1 j ≠ (x : ℤ)) ((14 * n + 7) / 10) = n := by
    intro n
    have hrlt : n % 5 < 5 := Nat.mod_lt n (by norm_num)
    have hcases : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
    rcases hcases with hr | hr | hr | hr | hr
    · have hcinner : Nat.count (fun x : ℕ => ∀ j, P10901798920206559164.f1 j ≠ (x : ℤ))
          ((14 * (n % 5) + 7) / 10) = 0 := by
        rw [hr]
        simpa using hc0
      rw [hsform n, hcount_period, hcinner]
      omega
    · have hcinner : Nat.count (fun x : ℕ => ∀ j, P10901798920206559164.f1 j ≠ (x : ℤ))
          ((14 * (n % 5) + 7) / 10) = 1 := by
        rw [hr]
        simpa using hc2
      rw [hsform n, hcount_period, hcinner]
      omega
    · have hcinner : Nat.count (fun x : ℕ => ∀ j, P10901798920206559164.f1 j ≠ (x : ℤ))
          ((14 * (n % 5) + 7) / 10) = 2 := by
        rw [hr]
        simpa using hc3
      rw [hsform n, hcount_period, hcinner]
      omega
    · have hcinner : Nat.count (fun x : ℕ => ∀ j, P10901798920206559164.f1 j ≠ (x : ℤ))
          ((14 * (n % 5) + 7) / 10) = 3 := by
        rw [hr]
        simpa using hc4
      rw [hsform n, hcount_period, hcinner]
      omega
    · have hcinner : Nat.count (fun x : ℕ => ∀ j, P10901798920206559164.f1 j ≠ (x : ℤ))
          ((14 * (n % 5) + 7) / 10) = 4 := by
        rw [hr]
        simpa using hc6
      rw [hsform n, hcount_period, hcinner]
      omega
  intro n
  simp only [P10901798920206559164.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
  have hpsn : ∀ j, P10901798920206559164.f1 j ≠ (((14 * n + 7) / 10 : ℕ) : ℤ) := hp_s n
  have hpsn_mem : (14 * n + 7) / 10 ∈ {x : ℕ | ∀ j, P10901798920206559164.f1 j ≠ (x : ℤ)} := hp_s n
  have hinf_set : Set.Infinite {x : ℕ | ∀ j, P10901798920206559164.f1 j ≠ (x : ℤ)} := hinf
  have hnth : Nat.nth (fun x : ℕ => ∀ j, P10901798920206559164.f1 j ≠ (x : ℤ))
      (Nat.count (fun x : ℕ => ∀ j, P10901798920206559164.f1 j ≠ (x : ℤ)) ((14 * n + 7) / 10)) =
      (14 * n + 7) / 10 := by
    apply Nat.nth_count <;> assumption
  rw [hcount_s n] at hnth
  rw [hnth, hs_eq n]
