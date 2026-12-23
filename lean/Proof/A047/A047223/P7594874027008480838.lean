import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[∏{d}[n, C(3, C(3, #))]]` -/
theorem A047223.P7594874027008480838.correct : A047223.P7594874027008480838.Spec := by
  intro n
  have hfactor_one : ∀ d : ℕ, d ≠ 0 → d ≠ 3 → Nat.choose 3 (Nat.choose 3 d) = 1 := by
    intro d hd0 hd3
    by_cases h1 : d = 1
    · subst h1
      decide
    by_cases h2 : d = 2
    · subst h2
      decide
    have hd : 3 < d := by omega
    rw [Nat.choose_eq_zero_of_lt hd]
    decide
  have hf1_zero : P7594874027008480838.f1 0 = 1 := by
    simp [P7594874027008480838.f1, P7594874027008480838.f2]
  have hf1_pos : ∀ j : ℕ, 0 < j → P7594874027008480838.f1 j = if 3 ∣ j then 3 else 1 := by
    intro j hj
    by_cases h3dvd : 3 ∣ j
    · rw [if_pos h3dvd]
      have hsubset : ({1, 3} : Finset ℕ) ⊆ Nat.divisors j := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · rw [Nat.mem_divisors]
          exact ⟨one_dvd _, by omega⟩
        · rw [Nat.mem_divisors]
          exact ⟨h3dvd, by omega⟩
      have hxfac : ∀ x ∈ Nat.divisors j, x ∉ ({1, 3} : Finset ℕ) → Nat.choose 3 (Nat.choose 3 x) = 1 := by
        intro x hx hxnot
        have hxpos : 0 < x := Nat.pos_of_mem_divisors hx
        have hxne : x ≠ 1 ∧ x ≠ 3 := by simpa using hxnot
        exact hfactor_one x (by omega) hxne.2
      simp only [P7594874027008480838.f1, P7594874027008480838.f2, SequenceMachineLib.memo_apply]
      rw [← Finset.prod_subset hsubset hxfac, Finset.prod_pair (by norm_num : (1 : ℕ) ≠ 3)]
      decide
    · rw [if_neg h3dvd]
      have hsubset : ({1} : Finset ℕ) ⊆ Nat.divisors j := by
        rw [Finset.singleton_subset_iff, Nat.mem_divisors]
        exact ⟨one_dvd _, by omega⟩
      have hxfac : ∀ x ∈ Nat.divisors j, x ∉ ({1} : Finset ℕ) → Nat.choose 3 (Nat.choose 3 x) = 1 := by
        intro x hx hxnot
        have hxpos : 0 < x := Nat.pos_of_mem_divisors hx
        have hxne1 : x ≠ 1 := by simpa using hxnot
        have hxne3 : x ≠ 3 := by
          intro hxx
          subst hxx
          exact h3dvd (Nat.mem_divisors.mp hx).1
        exact hfactor_one x (by omega) hxne3
      simp only [P7594874027008480838.f1, P7594874027008480838.f2, SequenceMachineLib.memo_apply]
      rw [← Finset.prod_subset hsubset hxfac, Finset.prod_singleton]
      decide
  have hsum : ∀ n : ℕ, P7594874027008480838.a n = n + 1 + 2 * (n / 3) := by
    intro n
    induction n with
    | zero => simp [P7594874027008480838.a, hf1_zero]
    | succ n ih =>
        have hstep : P7594874027008480838.a (n + 1) = P7594874027008480838.a n + P7594874027008480838.f1 (n + 1) := by
          simp only [P7594874027008480838.a, SequenceMachineLib.memo_apply, Finset.sum_range_succ]
        rw [hstep, ih, hf1_pos (n + 1) (by omega)]
        by_cases h3dvd : 3 ∣ (n + 1)
        · rw [if_pos h3dvd]
          obtain ⟨k, hk⟩ := h3dvd
          omega
        · rw [if_neg h3dvd]
          omega
  have hfloor : ⌊(n : ℚ) / 3⌋ = ((n / 3 : ℕ) : ℤ) := by
    have hdecomp : 3 * (n / 3) + n % 3 = n := Nat.div_add_mod n 3
    have hmodlt : n % 3 < 3 := Nat.mod_lt n (by norm_num)
    have hdecompQ : (3 : ℚ) * ((n / 3 : ℕ) : ℚ) + ((n % 3 : ℕ) : ℚ) = (n : ℚ) := by exact_mod_cast hdecomp
    have hmodltQ : ((n % 3 : ℕ) : ℚ) < 3 := by exact_mod_cast hmodlt
    have hmodnn : (0 : ℚ) ≤ ((n % 3 : ℕ) : ℚ) := by positivity
    rw [Int.floor_eq_iff, Int.cast_natCast]
    constructor <;> linarith
  rw [hsum n]
  simp only [A047223, A047223.P7534616584620956338.a, SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  rw [hfloor]
  push_cast
  ring
