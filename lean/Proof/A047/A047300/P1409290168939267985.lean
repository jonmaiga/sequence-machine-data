import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[comp[n²%7+n]-3]` -/
theorem A047300.P1409290168939267985.correct : A047300.P1409290168939267985.Spec := by
  intro n
  classical
  set g : ℕ → ℕ := fun n => 7 * (n / 4) + n % 4 + (n % 4) / 3 + 2 with hgdef
  have hg_apply : ∀ k : ℕ, g k = 7 * (k / 4) + k % 4 + (k % 4) / 3 + 2 := by
    intro k
    rfl
  have hf2 : ∀ j : ℕ, P1409290168939267985.f2 j = j ^ 2 % 7 + j := by
    intro j
    simp only [P1409290168939267985.f2, SequenceMachineLib.memo_apply]
  have hf2_ex : ∀ x : ℕ, (∃ j : ℕ, P1409290168939267985.f2 j = x) ↔
      x % 7 = 0 ∨ x % 7 = 2 ∨ x % 7 = 5 ∨ x % 7 = 6 := by
    intro x
    constructor
    · rintro ⟨j, hj⟩
      have hjx : j ^ 2 % 7 + j = x := by
        rw [← hj, hf2 j]
      have hcases : j % 7 = 0 ∨ j % 7 = 1 ∨ j % 7 = 2 ∨ j % 7 = 3 ∨
          j % 7 = 4 ∨ j % 7 = 5 ∨ j % 7 = 6 := by
        have hlt := Nat.mod_lt j (show 0 < 7 by norm_num)
        omega
      have hpow0 : j ^ 2 % 7 = (j % 7) ^ 2 % 7 := Nat.pow_mod j 2 7
      rcases hcases with h | h | h | h | h | h | h <;>
        rw [h] at hpow0 <;> norm_num at hpow0 <;> omega
    · intro hx
      rcases hx with h | h | h | h
      · refine ⟨x, ?_⟩
        rw [hf2 x]
        have hpow := Nat.pow_mod x 2 7
        rw [h] at hpow
        norm_num at hpow
        omega
      · refine ⟨x - 1, ?_⟩
        rw [hf2 (x - 1)]
        have hmod : (x - 1) % 7 = 1 := by omega
        have hpow := Nat.pow_mod (x - 1) 2 7
        rw [hmod] at hpow
        norm_num at hpow
        omega
      · refine ⟨x - 2, ?_⟩
        rw [hf2 (x - 2)]
        have hmod : (x - 2) % 7 = 3 := by omega
        have hpow := Nat.pow_mod (x - 2) 2 7
        rw [hmod] at hpow
        norm_num at hpow
        omega
      · refine ⟨x - 4, ?_⟩
        rw [hf2 (x - 4)]
        have hmod : (x - 4) % 7 = 2 := by omega
        have hpow := Nat.pow_mod (x - 4) 2 7
        rw [hmod] at hpow
        norm_num at hpow
        omega
  have hp2 : ∀ x : ℕ, (∀ j : ℕ, P1409290168939267985.f2 j ≠ x) ↔
      x % 7 = 1 ∨ x % 7 = 3 ∨ x % 7 = 4 := by
    intro x
    constructor
    · intro h
      have hnex : ¬ ∃ j : ℕ, P1409290168939267985.f2 j = x := by
        rintro ⟨j, hj⟩
        exact h j hj
      have hcases : x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨
          x % 7 = 4 ∨ x % 7 = 5 ∨ x % 7 = 6 := by
        have hlt := Nat.mod_lt x (show 0 < 7 by norm_num)
        omega
      rcases hcases with h | h | h | h | h | h | h
      · exfalso
        exact hnex ((hf2_ex x).mpr (by omega))
      · omega
      · exfalso
        exact hnex ((hf2_ex x).mpr (by omega))
      · omega
      · omega
      · exfalso
        exact hnex ((hf2_ex x).mpr (by omega))
      · exfalso
        exact hnex ((hf2_ex x).mpr (by omega))
    · intro hx j hj
      have hex := (hf2_ex x).mp ⟨j, hj⟩
      omega
  have hinf2 : {x : ℕ | ∀ j : ℕ, P1409290168939267985.f2 j ≠ x}.Infinite := by
    refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => 7 * k + 1) ?_ ?_
    · intro a b hab
      have hab' : 7 * a + 1 = 7 * b + 1 := hab
      omega
    · intro k
      show ∀ j : ℕ, P1409290168939267985.f2 j ≠ 7 * k + 1
      exact (hp2 (7 * k + 1)).mpr (by omega)
  have hrange2 : Set.range (Nat.nth (fun x : ℕ => ∀ j : ℕ, P1409290168939267985.f2 j ≠ x)) =
      {x : ℕ | ∀ j : ℕ, P1409290168939267985.f2 j ≠ x} :=
    Nat.range_nth_of_infinite hinf2
  have hex_nth2 : ∀ y : ℕ, (∃ j : ℕ, Nat.nth (fun x : ℕ => ∀ j : ℕ, P1409290168939267985.f2 j ≠ x) j = y) ↔
      ∀ j : ℕ, P1409290168939267985.f2 j ≠ y := by
    intro y
    constructor
    · rintro ⟨j, hj⟩
      have hmem : y ∈ Set.range (Nat.nth (fun x : ℕ => ∀ j : ℕ, P1409290168939267985.f2 j ≠ x)) :=
        ⟨j, hj⟩
      rw [hrange2] at hmem
      exact hmem
    · intro hy
      have hmem : y ∈ Set.range (Nat.nth (fun x : ℕ => ∀ j : ℕ, P1409290168939267985.f2 j ≠ x)) := by
        rw [hrange2]
        exact hy
      obtain ⟨j, hj⟩ := hmem
      exact ⟨j, hj⟩
  have hf1_eq : ∀ j : ℕ, P1409290168939267985.f1 j =
      (Nat.nth (fun x : ℕ => ∀ j : ℕ, P1409290168939267985.f2 j ≠ x) j : ℤ) - 3 := by
    intro j
    simp only [P1409290168939267985.f1, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
  have hf1_ex : ∀ x : ℕ, (∃ j : ℕ, P1409290168939267985.f1 j = (x : ℤ)) ↔
      (x + 3) % 7 = 1 ∨ (x + 3) % 7 = 3 ∨ (x + 3) % 7 = 4 := by
    intro x
    have step1 : (∃ j : ℕ, P1409290168939267985.f1 j = (x : ℤ)) ↔
        ∃ j : ℕ, Nat.nth (fun x : ℕ => ∀ j : ℕ, P1409290168939267985.f2 j ≠ x) j = x + 3 := by
      constructor
      · rintro ⟨j, hj⟩
        refine ⟨j, ?_⟩
        rw [hf1_eq j] at hj
        omega
      · rintro ⟨j, hj⟩
        refine ⟨j, ?_⟩
        rw [hf1_eq j]
        omega
    rw [step1, hex_nth2 (x + 3), hp2 (x + 3)]
  have hp1 : ∀ x : ℕ, (∀ j : ℕ, P1409290168939267985.f1 j ≠ (x : ℤ)) ↔
      x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4 ∨ x % 7 = 6 := by
    intro x
    constructor
    · intro h
      have hnex : ¬ ∃ j : ℕ, P1409290168939267985.f1 j = (x : ℤ) := by
        rintro ⟨j, hj⟩
        exact h j hj
      rw [hf1_ex x] at hnex
      have hcases : x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨
          x % 7 = 4 ∨ x % 7 = 5 ∨ x % 7 = 6 := by
        have hlt := Nat.mod_lt x (show 0 < 7 by norm_num)
        omega
      rcases hcases with h | h | h | h | h | h | h <;> omega
    · intro hx j hj
      have hnex : ¬ ∃ j : ℕ, P1409290168939267985.f1 j = (x : ℤ) := by
        rw [hf1_ex x]
        omega
      exact hnex ⟨j, hj⟩
  have hinf1 : {x : ℕ | ∀ j : ℕ, P1409290168939267985.f1 j ≠ (x : ℤ)}.Infinite := by
    refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => 7 * k + 2) ?_ ?_
    · intro a b hab
      have hab' : 7 * a + 2 = 7 * b + 2 := hab
      omega
    · intro k
      show ∀ j : ℕ, P1409290168939267985.f1 j ≠ ((7 * k + 2 : ℕ) : ℤ)
      exact (hp1 (7 * k + 2)).mpr (by omega)
  have ha_eq : ∀ k : ℕ, P1409290168939267985.a k =
      Nat.nth (fun x : ℕ => ∀ j : ℕ, P1409290168939267985.f1 j ≠ (x : ℤ)) k := by
    intro k
    simp only [P1409290168939267985.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
  have hg_strict : StrictMono g := by
    intro a b hab
    rw [hg_apply a, hg_apply b]
    omega
  have hg_p : ∀ k : ℕ, g k % 7 = 2 ∨ g k % 7 = 3 ∨ g k % 7 = 4 ∨ g k % 7 = 6 := by
    intro k
    have hcases : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by
      have hlt := Nat.mod_lt k (show 0 < 4 by norm_num)
      omega
    rw [hg_apply k]
    rcases hcases with h | h | h | h <;> omega
  have hg_range : ∀ x : ℕ, (∀ j : ℕ, P1409290168939267985.f1 j ≠ (x : ℤ)) ↔ ∃ k : ℕ, g k = x := by
    intro x
    constructor
    · intro hx
      have hres := (hp1 x).mp hx
      rcases hres with h | h | h | h
      · refine ⟨4 * (x / 7), ?_⟩
        rw [hg_apply (4 * (x / 7))]
        omega
      · refine ⟨4 * (x / 7) + 1, ?_⟩
        rw [hg_apply (4 * (x / 7) + 1)]
        omega
      · refine ⟨4 * (x / 7) + 2, ?_⟩
        rw [hg_apply (4 * (x / 7) + 2)]
        omega
      · refine ⟨4 * (x / 7) + 3, ?_⟩
        rw [hg_apply (4 * (x / 7) + 3)]
        omega
    · rintro ⟨k, hk⟩
      apply (hp1 x).mpr
      rw [← hk]
      exact hg_p k
  have hnth_strict : StrictMono (Nat.nth (fun x : ℕ => ∀ j : ℕ, P1409290168939267985.f1 j ≠ (x : ℤ))) := by
    intro a b hab
    first
      | exact Nat.nth_lt_nth_of_infinite hinf1 hab
      | exact Nat.nth_lt_nth hinf1 hab
      | exact (Nat.nth_lt_nth_of_infinite hinf1).mpr hab
      | exact (Nat.nth_lt_nth hinf1).mpr hab
      | exact Nat.Infinite.nth_lt_nth hinf1 hab
      | exact (Nat.Infinite.nth_lt_nth hinf1).mpr hab
      | exact Set.Infinite.nth_lt_nth hinf1 hab
      | exact (Set.Infinite.nth_lt_nth hinf1).mpr hab
      | exact Nat.nth_strictMono_of_infinite hinf1 hab
      | exact (Nat.nth_strictMono_of_infinite hinf1) hab
      | exact Nat.nth_strictMono hinf1 hab
      | exact (Nat.nth_strictMono hinf1) hab
      | exact Nat.strictMono_nth_of_infinite hinf1 hab
      | exact (Nat.strictMono_nth_of_infinite hinf1) hab
      | exact Nat.Infinite.nth_strictMono hinf1 hab
      | exact (Nat.Infinite.nth_strictMono hinf1) hab
      | exact Set.Infinite.nth_strictMono hinf1 hab
      | exact (Set.Infinite.nth_strictMono hinf1) hab
      | exact Nat.nth_strict_mono_of_infinite hinf1 hab
      | exact?
  have hrange1 : Set.range (Nat.nth (fun x : ℕ => ∀ j : ℕ, P1409290168939267985.f1 j ≠ (x : ℤ))) =
      {x : ℕ | ∀ j : ℕ, P1409290168939267985.f1 j ≠ (x : ℤ)} :=
    Nat.range_nth_of_infinite hinf1
  have hg_nth : ∀ k : ℕ, g k = Nat.nth (fun x : ℕ => ∀ j : ℕ, P1409290168939267985.f1 j ≠ (x : ℤ)) k := by
    intro k
    refine Nat.strong_induction_on k ?_
    intro k IH
    rcases lt_trichotomy (g k)
        (Nat.nth (fun x : ℕ => ∀ j : ℕ, P1409290168939267985.f1 j ≠ (x : ℤ)) k) with hlt | heq | hgt
    · exfalso
      have hmem : g k ∈ Set.range (Nat.nth (fun x : ℕ => ∀ j : ℕ, P1409290168939267985.f1 j ≠ (x : ℤ))) := by
        rw [hrange1]
        exact (hp1 (g k)).mpr (hg_p k)
      obtain ⟨m, hm⟩ := hmem
      by_cases hm_lt : m < k
      · have ihm := IH m hm_lt
        have hmk : m = k := hg_strict.injective (ihm.trans hm)
        omega
      · have hle := hnth_strict.monotone (show k ≤ m by omega)
        omega
    · exact heq
    · exfalso
      have hpmem : ∀ j : ℕ, P1409290168939267985.f1 j ≠
          (Nat.nth (fun x : ℕ => ∀ j : ℕ, P1409290168939267985.f1 j ≠ (x : ℤ)) k : ℤ) := by
        have hmem : Nat.nth (fun x : ℕ => ∀ j : ℕ, P1409290168939267985.f1 j ≠ (x : ℤ)) k ∈
            Set.range (Nat.nth (fun x : ℕ => ∀ j : ℕ, P1409290168939267985.f1 j ≠ (x : ℤ))) :=
          ⟨k, rfl⟩
        rw [hrange1] at hmem
        exact hmem
      obtain ⟨m, hm⟩ := (hg_range _).mp hpmem
      by_cases hm_lt : m < k
      · have ihm := IH m hm_lt
        have hmk : m = k := hnth_strict.injective (ihm.symm.trans hm)
        omega
      · have hle := hg_strict.monotone (show k ≤ m by omega)
        omega
  have ha_g : ∀ k : ℕ, P1409290168939267985.a k = g k := by
    intro k
    rw [ha_eq k, ← hg_nth k]
  have hb0 : P18184211925873026198.a 0 = 2 := by
    simp only [P18184211925873026198.a]
    rw [SequenceMachineLib.rec_of_lt _ _ (by decide)]
    decide
  have hb1 : P18184211925873026198.a 1 = 3 := by
    simp only [P18184211925873026198.a]
    rw [SequenceMachineLib.rec_of_lt _ _ (by decide)]
    decide
  have hb2 : P18184211925873026198.a 2 = 4 := by
    simp only [P18184211925873026198.a]
    rw [SequenceMachineLib.rec_of_lt _ _ (by decide)]
    decide
  have hb3 : P18184211925873026198.a 3 = 6 := by
    simp only [P18184211925873026198.a]
    rw [SequenceMachineLib.rec_of_lt _ _ (by decide)]
    decide
  have hb4 : P18184211925873026198.a 4 = 9 := by
    simp only [P18184211925873026198.a]
    rw [SequenceMachineLib.rec_of_lt _ _ (by decide)]
    decide
  have hbrec : ∀ k : ℕ, 5 ≤ k → P18184211925873026198.a k =
      P18184211925873026198.a (k - 1) + P18184211925873026198.a (k - 4) -
        P18184211925873026198.a (k - 5) := by
    intro k hk
    have hlen : ([2, 3, 4, 6, 9] : List ℤ).length ≤ k := by
      simp only [List.length_cons, List.length_nil]
      omega
    simp only [P18184211925873026198.a]
    rw [SequenceMachineLib.rec_of_le _ _ hlen]
    simp [show k - 1 < k by omega, show k - 4 < k by omega, show k - 5 < k by omega]
  have hgrec : ∀ k : ℕ, 5 ≤ k → ((g k : ℕ) : ℤ) =
      ((g (k - 1) : ℕ) : ℤ) + ((g (k - 4) : ℕ) : ℤ) - ((g (k - 5) : ℕ) : ℤ) := by
    intro k hk
    rw [hg_apply k, hg_apply (k - 1), hg_apply (k - 4), hg_apply (k - 5)]
    omega
  have hbg : ∀ k : ℕ, P18184211925873026198.a k = ((g k : ℕ) : ℤ) := by
    intro k
    refine Nat.strong_induction_on k ?_
    intro k IH
    by_cases hk5 : k < 5
    · have hk0 : 0 ≤ k := Nat.zero_le k
      interval_cases k <;> norm_num [hb0, hb1, hb2, hb3, hb4, hg_apply]
    · have hk5' : 5 ≤ k := by omega
      rw [hbrec k hk5', hgrec k hk5', IH (k - 1) (by omega), IH (k - 4) (by omega),
        IH (k - 5) (by omega)]
  have hA : A047300 (n + 1) = P18184211925873026198.a n := by
    simp [A047300]
  rw [hA, ha_g n, hbg n]
