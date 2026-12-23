import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[or(3, n)-1]+n+1` -/
theorem A047282.P16301819716081360763.correct : A047282.P16301819716081360763.Spec := by
  classical
  have hf1 : ∀ j, P16301819716081360763.f1 j = (Nat.lor 3 j : ℤ) - 1 := by
    intro j
    simp [P16301819716081360763.f1]
  have hlor_form : ∀ j : ℕ, Nat.lor 3 j = 4 * (j / 4) + 3 := by
    intro j
    apply Nat.eq_of_testBit_eq
    intro i
    show (3 ||| j).testBit i = (4 * (j / 4) + 3).testBit i
    cases i with
    | zero =>
      have hodd : Odd (4 * (j / 4) + 3) := ⟨2 * (j / 4) + 1, by ring⟩
      simp [Nat.testBit_lor, hodd] <;> omega
    | succ i =>
      cases i with
      | zero =>
        have hodd : Odd (2 * (j / 4) + 1) := ⟨j / 4, by ring⟩
        have e_div : (4 * (j / 4) + 3) / 2 = 2 * (j / 4) + 1 := by omega
        rw [Nat.testBit_lor]
        simp only [Nat.testBit_succ]
        simp [e_div, hodd]
      | succ i =>
        have e1 : j / 2 / 2 = j / 4 := by omega
        have e2 : (4 * (j / 4) + 3) / 2 / 2 = j / 4 := by omega
        have e3 : (3 : ℕ) / 2 / 2 = 0 := rfl
        rw [Nat.testBit_lor]
        simp only [Nat.testBit_succ]
        simp only [e1, e2, e3]
        simp
  have hp : ∀ x : ℕ, (∀ j, P16301819716081360763.f1 j ≠ (x : ℤ)) ↔ x % 4 ≠ 2 := by
    intro x
    constructor
    · intro h hx
      apply h (x + 1)
      have hmod1 : (x + 1) % 4 = 3 := by omega
      have hlorx : Nat.lor 3 (x + 1) = x + 1 := by
        rw [hlor_form]
        have hdm := Nat.div_add_mod (x + 1) 4
        omega
      rw [hf1, hlorx]
      push_cast
      omega
    · intro h j hj
      rw [hf1] at hj
      have hmod : (Nat.lor 3 j) % 4 = 3 := by
        rw [hlor_form]
        omega
      have hnat : Nat.lor 3 j = x + 1 := by
        have hjz : (Nat.lor 3 j : ℤ) = ((x + 1 : ℕ) : ℤ) := by
          push_cast
          omega
        exact_mod_cast hjz
      apply h
      omega
  have hcount : ∀ m : ℕ, Nat.count (fun x => ∀ j, P16301819716081360763.f1 j ≠ (x : ℤ)) m =
      3 * (m / 4) + min (m % 4) 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      by_cases hm : ∀ j, P16301819716081360763.f1 j ≠ (m : ℤ)
      · rw [if_pos hm]
        have hm4 : m % 4 ≠ 2 := (hp m).mp hm
        have hdm := Nat.div_add_mod m 4
        have hlt : m % 4 < 4 := Nat.mod_lt _ (by norm_num)
        omega
      · rw [if_neg hm]
        have hm4 : m % 4 = 2 := by
          by_contra hne
          exact hm ((hp m).mpr hne)
        have hdm := Nat.div_add_mod m 4
        have hlt : m % 4 < 4 := Nat.mod_lt _ (by norm_num)
        omega
  have hinf : {x : ℕ | ∀ j, P16301819716081360763.f1 j ≠ (x : ℤ)}.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro a
    refine ⟨4 * (a + 1), ?_, by omega⟩
    apply (hp _).mpr
    omega
  have hn_th : ∀ n : ℕ, Nat.nth (fun x => ∀ j, P16301819716081360763.f1 j ≠ (x : ℤ)) n =
      4 * (n / 3) + (n % 3) + (n % 3) / 2 := by
    intro n
    have hmem := Nat.nth_mem_of_infinite hinf n
    have hc := Nat.count_nth_of_infinite hinf n
    rw [hcount (Nat.nth (fun x => ∀ j, P16301819716081360763.f1 j ≠ (x : ℤ)) n)] at hc
    have hmem4 : (Nat.nth (fun x => ∀ j, P16301819716081360763.f1 j ≠ (x : ℤ)) n) % 4 ≠ 2 :=
      (hp _).mp hmem
    have h1 := Nat.div_add_mod (Nat.nth (fun x => ∀ j, P16301819716081360763.f1 j ≠ (x : ℤ)) n) 4
    have h2 := Nat.div_add_mod n 3
    have hlt1 : (Nat.nth (fun x => ∀ j, P16301819716081360763.f1 j ≠ (x : ℤ)) n) % 4 < 4 :=
      Nat.mod_lt _ (by norm_num)
    have hlt2 : n % 3 < 3 := Nat.mod_lt _ (by norm_num)
    omega
  have hfloor : ∀ m : ℕ, ⌊(m : ℚ) / 3⌋ = ((m / 3 : ℕ) : ℤ) := by
    intro m
    have hdm := Nat.div_add_mod m 3
    have hlt : m % 3 < 3 := Nat.mod_lt _ (by norm_num)
    have hleQ : ((m / 3 : ℕ) : ℚ) * 3 ≤ (m : ℚ) := by
      exact_mod_cast (show (m / 3) * 3 ≤ m by omega)
    have hltQ : (m : ℚ) < ((m / 3 : ℕ) : ℚ) * 3 + 3 := by
      exact_mod_cast (show m < (m / 3) * 3 + 3 by omega)
    rw [Int.floor_eq_iff]
    simp only [Int.cast_natCast]
    constructor
    · rw [le_div_iff₀ (by norm_num : (0 : ℚ) < 3)]
      linarith
    · rw [div_lt_iff₀ (by norm_num : (0 : ℚ) < 3)]
      linarith
  intro n
  have ha : P16301819716081360763.a n =
      4 * (n / 3) + (n % 3) + (n % 3) / 2 + (n + 1) := by
    simp only [P16301819716081360763.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    rw [hn_th n]
  have hA : A047282 (n + 1) =
      2 * ((n : ℤ) + 1) - 1 + ⌊(((n + 1 : ℕ) : ℚ)) / 3⌋ := by
    simp [A047282, A047282.P12566216436458773350.a]
  rw [ha, hA, hfloor (n + 1)]
  have hdm := Nat.div_add_mod n 3
  have hdm1 := Nat.div_add_mod (n + 1) 3
  have hlt : n % 3 < 3 := Nat.mod_lt _ (by norm_num)
  push_cast
  omega
