import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[∑{d}[n, C(2, #)]]` -/
theorem A047215.P17731559972711365042.correct : A047215.P17731559972711365042.Spec := by
  intro n
  have hf2 : ∀ k : ℕ, P17731559972711365042.f2 k = k := by
    intro k
    simp [P17731559972711365042.f2]
  have hf1def : ∀ k : ℕ, P17731559972711365042.f1 k =
      ∑ d ∈ Nat.divisors k, Nat.choose 2 d := by
    intro k
    simp [P17731559972711365042.f1, hf2]
  have hf1zero : P17731559972711365042.f1 0 = 0 := by
    rw [hf1def 0]
    simp
  have hf1pos : ∀ k : ℕ, k ≠ 0 → P17731559972711365042.f1 k =
      2 + (if 2 ∣ k then 1 else 0) := by
    intro k hk
    rw [hf1def k]
    by_cases h2dvd : 2 ∣ k
    · rw [if_pos h2dvd]
      have hsub : ({1, 2} : Finset ℕ) ⊆ Nat.divisors k := by
        intro d hd
        simp only [Finset.mem_insert, Finset.mem_singleton] at hd
        rcases hd with rfl | rfl
        · exact Nat.mem_divisors.mpr ⟨one_dvd k, hk⟩
        · exact Nat.mem_divisors.mpr ⟨h2dvd, hk⟩
      have hsum : (∑ d ∈ Nat.divisors k, Nat.choose 2 d) =
          ∑ d ∈ ({1, 2} : Finset ℕ), Nat.choose 2 d := by
        symm
        refine Finset.sum_subset hsub ?_
        intro d hdS hdT
        have hdvd : d ∣ k := (Nat.mem_divisors.mp hdS).1
        have hdne0 : d ≠ 0 := by
          rintro rfl
          simp at hdvd
          exact hk hdvd
        have hdne1 : d ≠ 1 := by
          rintro rfl
          apply hdT
          simp
        have hdne2 : d ≠ 2 := by
          rintro rfl
          apply hdT
          simp
        exact Nat.choose_eq_zero_of_lt (by omega)
      rw [hsum, Finset.sum_pair (show (1 : ℕ) ≠ 2 by omega)]
      decide
    · rw [if_neg h2dvd]
      have hsub : ({1} : Finset ℕ) ⊆ Nat.divisors k := by
        intro d hd
        rw [Finset.mem_singleton] at hd
        subst hd
        exact Nat.mem_divisors.mpr ⟨one_dvd k, hk⟩
      have hsum : (∑ d ∈ Nat.divisors k, Nat.choose 2 d) =
          ∑ d ∈ ({1} : Finset ℕ), Nat.choose 2 d := by
        symm
        refine Finset.sum_subset hsub ?_
        intro d hdS hdT
        have hdvd : d ∣ k := (Nat.mem_divisors.mp hdS).1
        have hdne0 : d ≠ 0 := by
          rintro rfl
          simp at hdvd
          exact hk hdvd
        have hdne1 : d ≠ 1 := by
          rintro rfl
          apply hdT
          simp
        have hdne2 : d ≠ 2 := by
          rintro rfl
          exact h2dvd hdvd
        exact Nat.choose_eq_zero_of_lt (by omega)
      rw [hsum, Finset.sum_singleton]
      decide
  have ha_def : ∀ k : ℕ, P17731559972711365042.a k =
      ∑ j ∈ Finset.range (k + 1), P17731559972711365042.f1 j := by
    intro k
    simp [P17731559972711365042.a]
  have ha_eq : ∀ m : ℕ, P17731559972711365042.a m = 2 * m + m / 2 := by
    intro m
    induction m with
    | zero =>
      simp [P17731559972711365042.a, hf1zero]
    | succ m ih =>
      have ha_succ : P17731559972711365042.a (m + 1) =
          P17731559972711365042.a m + P17731559972711365042.f1 (m + 1) := by
        rw [ha_def (m + 1), ha_def m, Finset.sum_range_succ]
      rw [ha_succ, ih, hf1pos (m + 1) (by omega)]
      by_cases h : 2 ∣ m + 1
      · rw [if_pos h]
        omega
      · rw [if_neg h]
        omega
  have htarget : A047215 n = ⌊(5 * (n : ℚ)) / 2⌋ := by
    simp [A047215, A047215.P13086733239284223739.a]
  rw [htarget, ha_eq n]
  rcases Nat.even_or_odd n with hn | hn
  · obtain ⟨k, hk⟩ := hn
    rw [hk]
    have hdiv : (k + k) / 2 = k := by omega
    rw [hdiv]
    symm
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  · obtain ⟨k, hk⟩ := hn
    rw [hk]
    have hdiv : (2 * k + 1) / 2 = k := by omega
    rw [hdiv]
    symm
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
