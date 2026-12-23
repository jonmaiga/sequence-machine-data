import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[2*or(1, n)+n-1]` -/
theorem A047250.P4082957661387062191.correct : A047250.P4082957661387062191.Spec := by
  classical
  have hlor : ∀ j, Nat.lor 1 j = 2 * (j / 2) + 1 := by
    intro j
    apply Nat.eq_of_testBit_eq
    intro i
    show (1 ||| j).testBit i = (2 * (j / 2) + 1).testBit i
    rw [Nat.testBit_lor]
    cases i with
    | zero =>
      have h1 : Nat.testBit 1 0 = true := by decide
      have hmod : Nat.testBit (2 * (j / 2) + 1) 0 =
          Nat.testBit ((2 * (j / 2) + 1) % 2) 0 := by
        have h := Nat.testBit_mod_two_pow (2 * (j / 2) + 1) 1 0
        simpa using h.symm
      have hmodval : (2 * (j / 2) + 1) % 2 = 1 := by omega
      rw [hmod, hmodval, h1]
      simp
    | succ t =>
      have h1 : Nat.testBit 1 (t + 1) = false := by
        have hh := Nat.testBit_two_pow_of_ne (n := 0) (m := t + 1) (by omega)
        simpa using hh
      have hdiv : (2 * (j / 2) + 1) / 2 = j / 2 := by omega
      simp [h1, Nat.testBit_succ, hdiv]
  have hf : ∀ j, P4082957661387062191.f1 j =
      ((6 * (j / 2) + 1 + (j % 2) : ℕ) : ℤ) := by
    intro j
    have hjm : (j : ℤ) = 2 * ((j / 2 : ℕ) : ℤ) + ((j % 2 : ℕ) : ℤ) := by
      have h := Nat.div_add_mod j 2
      exact_mod_cast h.symm
    simp only [P4082957661387062191.f1, SequenceMachineLib.memo_apply]
    rw [hlor j]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
    linarith [hjm]
  have hp : ∀ x : ℕ, (∀ j, P4082957661387062191.f1 j ≠ (x : ℤ)) ↔
      x % 6 = 0 ∨ x % 6 = 3 ∨ x % 6 = 4 ∨ x % 6 = 5 := by
    intro x
    constructor
    · intro h
      have hx : x % 6 = 0 ∨ x % 6 = 1 ∨ x % 6 = 2 ∨ x % 6 = 3 ∨ x % 6 = 4 ∨
          x % 6 = 5 := by omega
      rcases hx with hx | hx | hx | hx | hx | hx
      · exact Or.inl hx
      · exfalso
        apply h (2 * (x / 6))
        rw [hf (2 * (x / 6))]
        have hnat : 6 * ((2 * (x / 6)) / 2) + 1 + ((2 * (x / 6)) % 2) = x := by
          omega
        exact_mod_cast hnat
      · exfalso
        apply h (2 * (x / 6) + 1)
        rw [hf (2 * (x / 6) + 1)]
        have hnat : 6 * ((2 * (x / 6) + 1) / 2) + 1 +
            ((2 * (x / 6) + 1) % 2) = x := by omega
        exact_mod_cast hnat
      · exact Or.inr (Or.inl hx)
      · exact Or.inr (Or.inr (Or.inl hx))
      · exact Or.inr (Or.inr (Or.inr hx))
    · intro hx j hj
      rw [hf j] at hj
      have hnat : 6 * (j / 2) + 1 + (j % 2) = x := by exact_mod_cast hj
      have hj2 : j % 2 < 2 := Nat.mod_lt _ (by norm_num)
      rcases hx with hx | hx | hx | hx <;> omega
  have hcount : ∀ m : ℕ,
      Nat.count (fun x => ∀ j, P4082957661387062191.f1 j ≠ (x : ℤ)) m =
      4 * (m / 6) + min (m % 6) 1 + min ((m % 6) - 3) 1 +
        min ((m % 6) - 4) 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      by_cases hm : ∀ j, P4082957661387062191.f1 j ≠ (m : ℤ)
      · rw [if_pos hm]
        have hm6 := (hp m).mp hm
        rcases hm6 with hm6 | hm6 | hm6 | hm6 <;> omega
      · rw [if_neg hm]
        have hm6 : m % 6 = 1 ∨ m % 6 = 2 := by
          have hnot : ¬ (m % 6 = 0 ∨ m % 6 = 3 ∨ m % 6 = 4 ∨ m % 6 = 5) := by
            intro hh
            exact hm ((hp m).mpr hh)
          omega
        rcases hm6 with hm6 | hm6 <;> omega
  have hinf : {x : ℕ | ∀ j, P4082957661387062191.f1 j ≠ (x : ℤ)}.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro a
    refine ⟨6 * (a + 1), ?_, by omega⟩
    apply (hp _).mpr
    exact Or.inl (by omega)
  have hn_th : ∀ n : ℕ,
      Nat.nth (fun x => ∀ j, P4082957661387062191.f1 j ≠ (x : ℤ)) n =
      6 * (n / 4) + (n % 4) + 2 * min (n % 4) 1 := by
    intro n
    have hmem := Nat.nth_mem_of_infinite hinf n
    have hc := Nat.count_nth_of_infinite hinf n
    rw [hcount (Nat.nth (fun x => ∀ j,
      P4082957661387062191.f1 j ≠ (x : ℤ)) n)] at hc
    have hmem6 := (hp _).mp hmem
    have h1 := Nat.div_add_mod
      (Nat.nth (fun x => ∀ j, P4082957661387062191.f1 j ≠ (x : ℤ)) n) 6
    have h3 := Nat.div_add_mod n 4
    rcases hmem6 with hm | hm | hm | hm <;> omega
  have hrec : ∀ n, A047250.P17730186097441094621.a n =
      6 * (n / 4) + (n % 4) + 2 * min (n % 4) 1 := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n ih
    by_cases hn : n < 4
    · have hcases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
      rcases hcases with rfl | rfl | rfl | rfl
      · have h0 : A047250.P17730186097441094621.a 0 = 0 := by
          show SequenceMachineLib.rec [0, 3, 4, 5]
            (fun n a => a (n - 4) + 6) 0 = 0
          rw [SequenceMachineLib.rec_of_lt _ _ (by decide)]
          decide
        rw [h0]
        decide
      · have h1 : A047250.P17730186097441094621.a 1 = 3 := by
          show SequenceMachineLib.rec [0, 3, 4, 5]
            (fun n a => a (n - 4) + 6) 1 = 3
          rw [SequenceMachineLib.rec_of_lt _ _ (by decide)]
          decide
        rw [h1]
        decide
      · have h2 : A047250.P17730186097441094621.a 2 = 4 := by
          show SequenceMachineLib.rec [0, 3, 4, 5]
            (fun n a => a (n - 4) + 6) 2 = 4
          rw [SequenceMachineLib.rec_of_lt _ _ (by decide)]
          decide
        rw [h2]
        decide
      · have h3 : A047250.P17730186097441094621.a 3 = 5 := by
          show SequenceMachineLib.rec [0, 3, 4, 5]
            (fun n a => a (n - 4) + 6) 3 = 5
          rw [SequenceMachineLib.rec_of_lt _ _ (by decide)]
          decide
        rw [h3]
        decide
    · have hge : 4 ≤ n := by omega
      have hle : [0, 3, 4, 5].length ≤ n := by simpa using hge
      have hstep : A047250.P17730186097441094621.a n =
          A047250.P17730186097441094621.a (n - 4) + 6 := by
        show SequenceMachineLib.rec [0, 3, 4, 5]
            (fun n a => a (n - 4) + 6) n =
          SequenceMachineLib.rec [0, 3, 4, 5]
            (fun n a => a (n - 4) + 6) (n - 4) + 6
        rw [SequenceMachineLib.rec_of_le _ _ hle]
        dsimp only
        rw [if_pos (by omega)]
      rw [hstep, ih (n - 4) (by omega)]
      omega
  intro n
  have ha : P4082957661387062191.a n =
      Nat.nth (fun x => ∀ j, P4082957661387062191.f1 j ≠ (x : ℤ)) n := by
    simp only [P4082957661387062191.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
  have hA : A047250 (n + 1) =
      (A047250.P17730186097441094621.a n : ℤ) := by simp [A047250]
  rw [ha, hn_th n, hA, hrec n]
