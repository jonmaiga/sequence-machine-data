import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[∑[3+n%2]-1]` -/
theorem A047367.P17349952538550682842.correct : A047367.P17349952538550682842.Spec := by
  intro n
  classical
  have hf2 : ∀ j, P17349952538550682842.f2 j = 3 + j % 2 := by
    intro j
    simp only [P17349952538550682842.f2, SequenceMachineLib.memo_apply]
  have hf1_succ : ∀ m, P17349952538550682842.f1 (m + 1) =
      P17349952538550682842.f1 m + (P17349952538550682842.f2 (m + 1) : ℤ) := by
    intro m
    simp only [P17349952538550682842.f1, SequenceMachineLib.memo_apply]
    rw [Finset.sum_range_succ]
    push_cast
    ring
  have hf1_zero : P17349952538550682842.f1 0 = 2 := by
    simp only [P17349952538550682842.f1, SequenceMachineLib.memo_apply,
      Finset.sum_range_one, hf2]
    norm_num
  have hf1_one : P17349952538550682842.f1 1 = 6 := by
    simp only [P17349952538550682842.f1, SequenceMachineLib.memo_apply,
      Finset.sum_range_succ, Finset.sum_range_one, hf2]
    norm_num
  have hform : ∀ k, P17349952538550682842.f1 (2 * k) = 7 * (k : ℤ) + 2 ∧
      P17349952538550682842.f1 (2 * k + 1) = 7 * (k : ℤ) + 6 := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, ?_⟩
      · simp [hf1_zero]
      · simp [hf1_one]
    | succ k ih =>
      have hA : P17349952538550682842.f1 (2 * (k + 1)) =
          P17349952538550682842.f1 (2 * k + 1) +
            (P17349952538550682842.f2 (2 * (k + 1)) : ℤ) := by
        have e : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
        rw [e]
        exact hf1_succ (2 * k + 1)
      have hB : P17349952538550682842.f1 (2 * (k + 1) + 1) =
          P17349952538550682842.f1 (2 * (k + 1)) +
            (P17349952538550682842.f2 (2 * (k + 1) + 1) : ℤ) :=
        hf1_succ (2 * (k + 1))
      have hf2a : P17349952538550682842.f2 (2 * (k + 1)) = 3 := by
        rw [hf2]
        omega
      have hf2b : P17349952538550682842.f2 (2 * (k + 1) + 1) = 4 := by
        rw [hf2]
        omega
      constructor
      · rw [hA, ih.2, hf2a]
        push_cast
        ring
      · rw [hB, hA, ih.2, hf2a, hf2b]
        push_cast
        ring
  have hp_iff : ∀ x : ℕ, (∀ j, P17349952538550682842.f1 j ≠ (x : ℤ)) ↔
      x % 7 ≠ 2 ∧ x % 7 ≠ 6 := by
    intro x
    constructor
    · intro h
      constructor
      · intro hx
        apply h (2 * (x / 7))
        rw [(hform (x / 7)).1]
        have hxeq : x = 7 * (x / 7) + 2 := by omega
        exact_mod_cast hxeq.symm
      · intro hx
        apply h (2 * (x / 7) + 1)
        rw [(hform (x / 7)).2]
        have hxeq : x = 7 * (x / 7) + 6 := by omega
        exact_mod_cast hxeq.symm
    · intro h j hj
      rcases (show j % 2 = 0 ∨ j % 2 = 1 by omega) with hj2 | hj2
      · have hj_eq : j = 2 * (j / 2) := by omega
        rw [hj_eq, (hform (j / 2)).1] at hj
        have hxmod : x % 7 = 2 := by omega
        exact h.1 hxmod
      · have hj_eq : j = 2 * (j / 2) + 1 := by omega
        rw [hj_eq, (hform (j / 2)).2] at hj
        have hxmod : x % 7 = 6 := by omega
        exact h.2 hxmod
  have hinf : {x : ℕ | ∀ j, P17349952538550682842.f1 j ≠ (x : ℤ)}.Infinite := by
    refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => 7 * k) ?_ ?_
    · intro a b hab
      have hab' : 7 * a = 7 * b := hab
      omega
    · intro k
      show ∀ j, P17349952538550682842.f1 j ≠ ((7 * k : ℕ) : ℤ)
      rw [hp_iff]
      constructor <;> omega
  have hfloor_eq : ∀ m, A047367 (m + 1) =
      ⌊(7 * (m : ℚ) + 1) / 5⌋ := by
    intro m
    simp only [A047367, P229363764808022562.a,
      SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  have hgφ : ∀ m, A047367 (m + 1) = (((7 * m + 1) / 5 : ℕ) : ℤ) := by
    intro m
    rw [hfloor_eq m, Int.floor_eq_iff]
    simp only [Int.cast_natCast]
    have hle : ((7 * m + 1) / 5) * 5 ≤ 7 * m + 1 := by omega
    have hlt : 7 * m + 1 < (((7 * m + 1) / 5) + 1) * 5 := by omega
    constructor
    · have hleQ : (((7 * m + 1) / 5 : ℕ) : ℚ) * 5 ≤ 7 * (m : ℚ) + 1 := by
        exact_mod_cast hle
      linarith
    · have hltQ : 7 * (m : ℚ) + 1 <
          ((((7 * m + 1) / 5 : ℕ) : ℚ) + 1) * 5 := by
        exact_mod_cast hlt
      linarith
  have hg_strict : StrictMono (fun m : ℕ => (7 * m + 1) / 5) := by
    intro a b hab
    show (7 * a + 1) / 5 < (7 * b + 1) / 5
    omega
  have hrange_g : Set.range (fun m : ℕ => (7 * m + 1) / 5) =
      {x : ℕ | ∀ j, P17349952538550682842.f1 j ≠ (x : ℤ)} := by
    ext x
    simp only [Set.mem_range, Set.mem_setOf_eq]
    constructor
    · rintro ⟨m, rfl⟩
      rw [hp_iff]
      show (7 * m + 1) / 5 % 7 ≠ 2 ∧ (7 * m + 1) / 5 % 7 ≠ 6
      obtain ⟨q, r, hr, hm⟩ : ∃ q r, r < 5 ∧ m = 5 * q + r :=
        ⟨m / 5, m % 5, Nat.mod_lt m (by norm_num), by omega⟩
      subst hm
      have hgm : (7 * (5 * q + r) + 1) / 5 = 7 * q + (7 * r + 1) / 5 := by omega
      rw [hgm]
      interval_cases r <;> constructor <;> omega
    · intro hx
      have hx2 := (hp_iff x).mp hx
      have hs : x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 3 ∨ x % 7 = 4 ∨ x % 7 = 5 := by
        omega
      rcases hs with hs | hs | hs | hs | hs
      · refine ⟨5 * (x / 7) + 0, ?_⟩
        show (7 * (5 * (x / 7) + 0) + 1) / 5 = x
        omega
      · refine ⟨5 * (x / 7) + 1, ?_⟩
        show (7 * (5 * (x / 7) + 1) + 1) / 5 = x
        omega
      · refine ⟨5 * (x / 7) + 2, ?_⟩
        show (7 * (5 * (x / 7) + 2) + 1) / 5 = x
        omega
      · refine ⟨5 * (x / 7) + 3, ?_⟩
        show (7 * (5 * (x / 7) + 3) + 1) / 5 = x
        omega
      · refine ⟨5 * (x / 7) + 4, ?_⟩
        show (7 * (5 * (x / 7) + 4) + 1) / 5 = x
        omega
  have hrange_nth := Nat.range_nth_of_infinite hinf
  have hrange_eq : Set.range
      (Nat.nth (fun x : ℕ => ∀ j, P17349952538550682842.f1 j ≠ (x : ℤ))) =
      Set.range (fun m : ℕ => (7 * m + 1) / 5) := by
    rw [hrange_nth, hrange_g]
  have ha_eq : ∀ m, P17349952538550682842.a m =
      Nat.nth (fun x : ℕ => ∀ j, P17349952538550682842.f1 j ≠ (x : ℤ)) m := by
    intro m
    simp only [P17349952538550682842.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
  have hf_lt : ∀ a b : ℕ, a < b →
      Nat.nth (fun x : ℕ => ∀ j, P17349952538550682842.f1 j ≠ (x : ℤ)) a <
      Nat.nth (fun x : ℕ => ∀ j, P17349952538550682842.f1 j ≠ (x : ℤ)) b := by
    first
      | exact fun a b hab => Nat.nth_lt_nth_of_infinite hinf hab
      | exact fun a b hab => Nat.nth_lt_nth_of_lt hinf hab
      | exact fun a b hab => Nat.nth_strictMonoOn_of_infinite hinf (Set.mem_univ a) (Set.mem_univ b) hab
      | exact fun a b hab => Nat.nth_strictMonoOn hinf (Set.mem_univ a) (Set.mem_univ b) hab
      | exact fun a b hab => (strictMonoOn_univ.mp (Nat.nth_strictMonoOn_of_infinite hinf)) hab
      | exact fun a b hab => (strictMonoOn_univ.mp (Nat.nth_strictMonoOn hinf)) hab
      | exact fun a b hab => Nat.nth_strictMonoOn_of_infinite hinf hab
      | exact fun a b hab => Nat.nth_strictMonoOn hinf hab
      | exact fun a b hab => Nat.nth_strictMono_of_infinite hinf hab
      | exact fun a b hab => Nat.nth_strictMono hinf hab
  have hf_strict : StrictMono
      (Nat.nth (fun x : ℕ => ∀ j, P17349952538550682842.f1 j ≠ (x : ℤ))) := by
    intro a b hab
    exact hf_lt a b hab
  have aux_lt : ∀ (f : ℕ → ℕ), StrictMono f → ∀ a b, f a < f b → a < b := by
    intro f hf a b h
    by_contra hc
    push_neg at hc
    rcases eq_or_lt_of_le hc with hEq | hLt
    · subst hEq
      exact lt_irrefl _ h
    · exact lt_irrefl _ (lt_trans h (hf hLt))
  have key : ∀ m, Nat.nth
      (fun x : ℕ => ∀ j, P17349952538550682842.f1 j ≠ (x : ℤ)) m =
      (7 * m + 1) / 5 := by
    intro m
    refine Nat.strong_induction_on m ?_
    intro m ih
    have hgn_mem : (fun t : ℕ => (7 * t + 1) / 5) m ∈
        Set.range (Nat.nth
          (fun x : ℕ => ∀ j, P17349952538550682842.f1 j ≠ (x : ℤ))) := by
      rw [hrange_eq]
      exact ⟨m, rfl⟩
    obtain ⟨u, hu⟩ := hgn_mem
    have hfn_mem : Nat.nth
        (fun x : ℕ => ∀ j, P17349952538550682842.f1 j ≠ (x : ℤ)) m ∈
        Set.range (fun t : ℕ => (7 * t + 1) / 5) := by
      rw [← hrange_eq]
      exact ⟨m, rfl⟩
    obtain ⟨v, hv⟩ := hfn_mem
    change (7 * v + 1) / 5 = Nat.nth
      (fun x : ℕ => ∀ j, P17349952538550682842.f1 j ≠ (x : ℤ)) m at hv
    rcases lt_trichotomy (Nat.nth
        (fun x : ℕ => ∀ j, P17349952538550682842.f1 j ≠ (x : ℤ)) m)
        ((7 * m + 1) / 5) with hlt | heq | hgt
    · have hv_lt : v < m := by
        apply aux_lt (fun t : ℕ => (7 * t + 1) / 5) hg_strict
        change (7 * v + 1) / 5 < (7 * m + 1) / 5
        rw [hv]
        exact hlt
      have hEqf : Nat.nth
          (fun x : ℕ => ∀ j, P17349952538550682842.f1 j ≠ (x : ℤ)) v =
          Nat.nth (fun x : ℕ => ∀ j, P17349952538550682842.f1 j ≠ (x : ℤ)) m :=
        (ih v hv_lt).trans hv
      have hvn : v = m := hf_strict.injective hEqf
      exact absurd hvn (ne_of_lt hv_lt)
    · exact heq
    · have hu_lt : u < m := by
        apply aux_lt _ hf_strict
        rw [hu]
        exact hgt
      have huu := ih u hu_lt
      have hEqg : (7 * u + 1) / 5 = (7 * m + 1) / 5 := by
        have e1 : (7 * u + 1) / 5 = Nat.nth
            (fun x : ℕ => ∀ j, P17349952538550682842.f1 j ≠ (x : ℤ)) u := huu.symm
        have e2 : Nat.nth
            (fun x : ℕ => ∀ j, P17349952538550682842.f1 j ≠ (x : ℤ)) u =
            (7 * m + 1) / 5 := hu
        exact e1.trans e2
      have hun : u = m := hg_strict.injective hEqg
      exact absurd hun (ne_of_lt hu_lt)
  rw [ha_eq n, key n]
  exact (hgφ n).symm
