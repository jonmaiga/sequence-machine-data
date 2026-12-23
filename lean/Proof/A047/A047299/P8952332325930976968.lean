import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[A047385(n+1)]` -/
theorem A047299.P8952332325930976968.correct : A047299.P8952332325930976968.Spec := by
  classical
  set p := fun x : ℕ => ∀ j, P8952332325930976968.f1 j ≠ (x : ℤ) with hp_def
  have hf_even : ∀ k : ℕ, P8952332325930976968.f1 (2 * k) = ((7 * k + 2 : ℕ) : ℤ) := by
    intro k
    have hfloor : ⌊(((2 * k : ℕ) : ℚ) + 1) / 2⌋ = (k : ℤ) := by
      rw [Int.floor_eq_iff]
      constructor <;> push_cast <;> linarith
    have hidx : 2 * k + 1 - 1 = 2 * k := by omega
    simp only [P8952332325930976968.f1, SequenceMachineLib.memo_apply, A047385, A047385.P5979542889575210673.a, hidx, hfloor]
    push_cast
    ring
  have hf_odd : ∀ k : ℕ, P8952332325930976968.f1 (2 * k + 1) = ((7 * k + 5 : ℕ) : ℤ) := by
    intro k
    have hfloor : ⌊(((2 * k + 1 : ℕ) : ℚ) + 1) / 2⌋ = (k : ℤ) + 1 := by
      rw [Int.floor_eq_iff]
      constructor <;> push_cast <;> linarith
    have hidx : 2 * k + 1 + 1 - 1 = 2 * k + 1 := by omega
    simp only [P8952332325930976968.f1, SequenceMachineLib.memo_apply, A047385, A047385.P5979542889575210673.a, hidx, hfloor]
    push_cast
    ring
  have hp_char : ∀ x : ℕ, p x ↔ x % 7 ≠ 2 ∧ x % 7 ≠ 5 := by
    intro x
    simp only [hp_def]
    constructor
    · intro hx
      refine ⟨?_, ?_⟩
      · intro hmod
        have hmem := hx (2 * (x / 7))
        rw [hf_even] at hmem
        apply hmem
        exact_mod_cast (show 7 * (x / 7) + 2 = x by omega)
      · intro hmod
        have hmem := hx (2 * (x / 7) + 1)
        rw [hf_odd] at hmem
        apply hmem
        exact_mod_cast (show 7 * (x / 7) + 5 = x by omega)
    · intro hx j hj
      obtain ⟨k, hk | hk⟩ : ∃ k, j = 2 * k ∨ j = 2 * k + 1 := ⟨j / 2, by omega⟩
      · subst hk
        rw [hf_even] at hj
        have hnat : 7 * k + 2 = x := by exact_mod_cast hj
        have hmod : x % 7 = 2 := by omega
        exact hx.1 hmod
      · subst hk
        rw [hf_odd] at hj
        have hnat : 7 * k + 5 = x := by exact_mod_cast hj
        have hmod : x % 7 = 5 := by omega
        exact hx.2 hmod
  have hsteps : ∀ k : ℕ,
      Nat.count p (7 * k + 1) = Nat.count p (7 * k) + 1 ∧
      Nat.count p (7 * k + 2) = Nat.count p (7 * k + 1) + 1 ∧
      Nat.count p (7 * k + 3) = Nat.count p (7 * k + 2) ∧
      Nat.count p (7 * k + 4) = Nat.count p (7 * k + 3) + 1 ∧
      Nat.count p (7 * k + 5) = Nat.count p (7 * k + 4) + 1 ∧
      Nat.count p (7 * k + 6) = Nat.count p (7 * k + 5) ∧
      Nat.count p (7 * k + 7) = Nat.count p (7 * k + 6) + 1 := by
    intro k
    have hp0 : p (7 * k) := (hp_char _).mpr (by omega)
    have hp1 : p (7 * k + 1) := (hp_char _).mpr (by omega)
    have hnp2 : ¬ p (7 * k + 2) := by
      rw [hp_char]
      omega
    have hp3 : p (7 * k + 3) := (hp_char _).mpr (by omega)
    have hp4 : p (7 * k + 4) := (hp_char _).mpr (by omega)
    have hnp5 : ¬ p (7 * k + 5) := by
      rw [hp_char]
      omega
    have hp6 : p (7 * k + 6) := (hp_char _).mpr (by omega)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [hp0] using Nat.count_succ (p := p) (7 * k)
    · simpa [hp1] using Nat.count_succ (p := p) (7 * k + 1)
    · simpa [hnp2] using Nat.count_succ (p := p) (7 * k + 2)
    · simpa [hp3] using Nat.count_succ (p := p) (7 * k + 3)
    · simpa [hp4] using Nat.count_succ (p := p) (7 * k + 4)
    · simpa [hnp5] using Nat.count_succ (p := p) (7 * k + 5)
    · simpa [hp6] using Nat.count_succ (p := p) (7 * k + 6)
  have hcount7 : ∀ k : ℕ, Nat.count p (7 * k) = 5 * k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      show Nat.count p (7 * k + 7) = 5 * (k + 1)
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hsteps k
      omega
  have hpt_count : ∀ n : ℕ, p ((7 * n + 2) / 5) ∧ Nat.count p ((7 * n + 2) / 5) = n := by
    intro n
    obtain ⟨k, r, hn, hr⟩ : ∃ k r, n = 5 * k + r ∧ r < 5 := ⟨n / 5, n % 5, by omega, by omega⟩
    subst hn
    have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
    rcases hr_cases with rfl | rfl | rfl | rfl | rfl
    · have ht : (7 * (5 * k + 0) + 2) / 5 = 7 * k := by omega
      rw [ht]
      constructor
      · exact (hp_char _).mpr (by omega)
      · simpa using hcount7 k
    · have ht : (7 * (5 * k + 1) + 2) / 5 = 7 * k + 1 := by omega
      rw [ht]
      constructor
      · exact (hp_char _).mpr (by omega)
      · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hsteps k
        have hc := hcount7 k
        omega
    · have ht : (7 * (5 * k + 2) + 2) / 5 = 7 * k + 3 := by omega
      rw [ht]
      constructor
      · exact (hp_char _).mpr (by omega)
      · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hsteps k
        have hc := hcount7 k
        omega
    · have ht : (7 * (5 * k + 3) + 2) / 5 = 7 * k + 4 := by omega
      rw [ht]
      constructor
      · exact (hp_char _).mpr (by omega)
      · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hsteps k
        have hc := hcount7 k
        omega
    · have ht : (7 * (5 * k + 4) + 2) / 5 = 7 * k + 6 := by omega
      rw [ht]
      constructor
      · exact (hp_char _).mpr (by omega)
      · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hsteps k
        have hc := hcount7 k
        omega
  have hinf : Set.Infinite {x : ℕ | p x} := by
    apply Set.infinite_of_forall_exists_gt
    intro a
    exact ⟨(7 * (a + 1) + 2) / 5, (hpt_count (a + 1)).1, by omega⟩
  have hnth : ∀ n : ℕ, Nat.nth p n = (7 * n + 2) / 5 := by
    intro n
    obtain ⟨hpt, hc⟩ := hpt_count n
    have key : Nat.nth p (Nat.count p ((7 * n + 2) / 5)) = (7 * n + 2) / 5 := by
      first | exact Nat.nth_count hpt | exact Nat.nth_count_of_infinite hpt | exact Nat.nth_count hinf hpt | exact Nat.nth_count_of_infinite hinf hpt | exact Nat.nth_count (Set.infinite_coe_iff.mpr hinf) hpt | exact Nat.nth_count_of_infinite (Set.infinite_coe_iff.mpr hinf) hpt | exact Nat.nth_count | exact Nat.nth_count_of_infinite
    rw [hc] at key
    exact key
  have hcast : ∀ n : ℕ, (((7 * n + 2) / 5 : ℕ) : ℤ) = A047299 (n + 1) := by
    intro n
    have hidx : n + 1 - 1 = n := by omega
    have h1i : 5 * ((7 * (n : ℤ) + 2) / 5) ≤ 7 * (n : ℤ) + 2 := by omega
    have h2i : 7 * (n : ℤ) + 2 < 5 * ((7 * (n : ℤ) + 2) / 5 + 1) := by omega
    have h1q : (5 : ℚ) * ((((7 * (n : ℤ) + 2) / 5 : ℤ)) : ℚ) ≤ 7 * (n : ℚ) + 2 := by exact_mod_cast h1i
    have h2q : 7 * (n : ℚ) + 2 < 5 * (((((7 * (n : ℤ) + 2) / 5 : ℤ)) : ℚ) + 1) := by exact_mod_cast h2i
    simp only [A047299, A047299.P833141866872838248.a, SequenceMachineLib.memo_apply, hidx]
    symm
    rw [Int.floor_eq_iff]
    constructor <;> push_cast <;> linarith
  intro n
  have ha : P8952332325930976968.a n = Nat.nth p n := by
    simp only [P8952332325930976968.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq, hp_def]
  rw [ha, hnth n, hcast n]
