import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `fp[floor(3*(n+2)/5)]` -/
theorem A047222.P502778090792887793.correct : A047222.P502778090792887793.Spec := by
  intro n
  have hB : ∀ m, A047222.P6769316524413247814.a m = (((5 * m + 1) / 3 : ℕ) : ℤ) := by
    intro m
    refine Nat.strong_induction_on m ?_
    intro m ih
    by_cases hm : m < 4
    · interval_cases m <;>
        norm_num [A047222.P6769316524413247814.a, SequenceMachineLib.rec_of_lt]
    · have hm4 : 4 ≤ m := by omega
      have hlen : ([0, 2, 3, 5] : List ℤ).length ≤ m := by
        simp
        omega
      have hrec := SequenceMachineLib.rec_of_le ([0, 2, 3, 5] : List ℤ)
        (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) hlen
      have hstep : A047222.P6769316524413247814.a m =
          A047222.P6769316524413247814.a (m - 1) +
          A047222.P6769316524413247814.a (m - 3) -
          A047222.P6769316524413247814.a (m - 4) := by
        simp only [A047222.P6769316524413247814.a]
        rw [hrec]
        simp [show m - 1 < m by omega, show m - 3 < m by omega,
          show m - 4 < m by omega]
      rw [hstep, ih (m - 1) (by omega), ih (m - 3) (by omega),
        ih (m - 4) (by omega)]
      have hnat : (5 * (m - 1) + 1) / 3 + (5 * (m - 3) + 1) / 3 =
          (5 * m + 1) / 3 + (5 * (m - 4) + 1) / 3 := by
        obtain ⟨t, ht⟩ : ∃ t, m = t + 4 := ⟨m - 4, by omega⟩
        obtain ⟨q, r, hr, htr⟩ : ∃ q r, r < 3 ∧ t = 3 * q + r := by
          refine ⟨t / 3, t % 3, Nat.mod_lt _ (by norm_num), ?_⟩
          have h := Nat.mod_add_div t 3
          omega
        rw [ht, htr]
        interval_cases r <;> omega
      have hℤ : (((5 * (m - 1) + 1) / 3 : ℕ) : ℤ) +
          (((5 * (m - 3) + 1) / 3 : ℕ) : ℤ) =
          (((5 * m + 1) / 3 : ℕ) : ℤ) +
          (((5 * (m - 4) + 1) / 3 : ℕ) : ℤ) := by exact_mod_cast hnat
      linarith
  set k := (5 * n + 1) / 3 with hkdef
  have hk_lb1 : 5 * n ≤ 3 * k + 1 := by omega
  have hk_ub : 3 * k ≤ 5 * n + 1 := by omega
  have hf1 : ∀ j : ℕ, P502778090792887793.f1 j = ⌊(3 * ((j : ℚ) + 2)) / 5⌋ := by
    intro j
    simp [P502778090792887793.f1]
  have hp_k : (n : ℤ) < P502778090792887793.f1 k := by
    rw [hf1 k]
    have hle : (n : ℚ) + 1 ≤ (3 * ((k : ℚ) + 2)) / 5 := by
      have hq : ((5 * n : ℕ) : ℚ) ≤ ((3 * k + 1 : ℕ) : ℚ) := by
        exact_mod_cast hk_lb1
      push_cast at hq
      linarith
    have hfloor : (n : ℤ) + 1 ≤ ⌊(3 * ((k : ℚ) + 2)) / 5⌋ := by
      apply Int.le_floor.mpr
      push_cast
      exact hle
    omega
  have hp_min : ∀ j : ℕ, j < k → ¬ ((n : ℤ) < P502778090792887793.f1 j) := by
    intro j hjlt hp
    rw [hf1 j] at hp
    have hfloor : (n : ℤ) + 1 ≤ ⌊(3 * ((j : ℚ) + 2)) / 5⌋ := by omega
    have hr := Int.le_floor.mp hfloor
    push_cast at hr
    have hle_nat : 5 * n ≤ 3 * j + 1 := by
      have hq : ((5 * n : ℕ) : ℚ) ≤ ((3 * j + 1 : ℕ) : ℚ) := by
        push_cast
        linarith
      exact_mod_cast hq
    omega
  have hcount_zero : ∀ m : ℕ, (∀ j, j < m → ¬ ((n : ℤ) < P502778090792887793.f1 j)) →
      Nat.count (fun j => (n : ℤ) < P502778090792887793.f1 j) m = 0 := by
    intro m
    induction m with
    | zero =>
        intro _
        simp
    | succ m ih =>
        intro h
        have hm : ¬ ((n : ℤ) < P502778090792887793.f1 m) := h m (by omega)
        have ih' := ih (fun j hj => h j (by omega))
        simp [Nat.count_succ, ih', hm]
  have hcount : Nat.count (fun j => (n : ℤ) < P502778090792887793.f1 j) k = 0 :=
    hcount_zero _ hp_min
  have hnth : Nat.nth (fun j => (n : ℤ) < P502778090792887793.f1 j) 0 = k := by
    have h := Nat.nth_count (p := fun j => (n : ℤ) < P502778090792887793.f1 j) hp_k
    rw [hcount] at h
    exact h
  have ha_eq : P502778090792887793.a n = k := by
    simp only [P502778090792887793.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq, hnth]
  rw [ha_eq]
  have hRhs : A047222 (n + 1) = (k : ℤ) := by
    have h1 : A047222 (n + 1) = A047222.P6769316524413247814.a n := by
      simp [A047222]
    rw [h1, hB n, hkdef]
  exact hRhs.symm
