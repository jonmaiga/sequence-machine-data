import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[or(3, n)]+n` -/
theorem A047349.P3856650081630916436.correct : A047349.P3856650081630916436.Spec := by
  classical
  have hf1 : ∀ j, P3856650081630916436.f1 j = Nat.lor 3 j := by
    intro j
    simp [P3856650081630916436.f1]
  have hlorJ : ∀ j : ℕ, Nat.lor 3 j = 4 * (j / 4) + 3 := by
    intro j
    apply Nat.eq_of_testBit_eq
    intro i
    show ((3 : ℕ) ||| j).testBit i = (4 * (j / 4) + 3).testBit i
    rw [Nat.testBit_lor]
    cases i with
    | zero =>
      have hodd : Odd (4 * (j / 4) + 3) := ⟨2 * (j / 4) + 1, by ring⟩
      have h30 : (3 : ℕ).testBit 0 = true := by decide
      simp [hodd, h30]
      omega
    | succ i =>
      cases i with
      | zero =>
        have e : (4 * (j / 4) + 3) / 2 = 2 * (j / 4) + 1 := by omega
        have hodd : Odd (2 * (j / 4) + 1) := ⟨j / 4, by ring⟩
        have h31 : (3 : ℕ).testBit 1 = true := by decide
        simp only [Nat.testBit_succ, e]
        simp [hodd, h31]
      | succ i =>
        have e1 : (4 * (j / 4) + 3) / 2 = 2 * (j / 4) + 1 := by omega
        have e2 : (2 * (j / 4) + 1) / 2 = j / 4 := by omega
        have e3 : j / 2 / 2 = j / 4 := by omega
        simp only [Nat.testBit_succ, e1, e2, e3]
        simp
  have hp : ∀ x : ℕ, (∀ j, P3856650081630916436.f1 j ≠ x) ↔ x % 4 ≠ 3 := by
    intro x
    constructor
    · intro h hx3
      apply h x
      rw [hf1, hlorJ]
      have hdm := Nat.div_add_mod x 4
      omega
    · intro h j hj
      apply h
      rw [← hj, hf1, hlorJ]
      omega
  have hcount : ∀ m : ℕ, Nat.count (fun x => ∀ j, P3856650081630916436.f1 j ≠ x) m =
      3 * (m / 4) + (m % 4) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      by_cases hm : ∀ j, P3856650081630916436.f1 j ≠ m
      · rw [if_pos hm]
        have hm4 : m % 4 ≠ 3 := (hp m).mp hm
        have hdm := Nat.div_add_mod m 4
        have hlt : m % 4 < 4 := Nat.mod_lt _ (by norm_num)
        omega
      · rw [if_neg hm]
        have hm4 : m % 4 = 3 := by
          by_contra hne
          exact hm ((hp m).mpr hne)
        have hdm := Nat.div_add_mod m 4
        have hlt : m % 4 < 4 := Nat.mod_lt _ (by norm_num)
        omega
  have hinf : {x : ℕ | ∀ j, P3856650081630916436.f1 j ≠ x}.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro a
    refine ⟨4 * (a + 1), ?_, by omega⟩
    apply (hp _).mpr
    omega
  have hn_th : ∀ n : ℕ, Nat.nth (fun x => ∀ j, P3856650081630916436.f1 j ≠ x) n =
      n + n / 3 := by
    intro n
    have hmem := Nat.nth_mem_of_infinite hinf n
    have hc := Nat.count_nth_of_infinite hinf n
    rw [hcount (Nat.nth (fun x => ∀ j, P3856650081630916436.f1 j ≠ x) n)] at hc
    have hmem4 : (Nat.nth (fun x => ∀ j, P3856650081630916436.f1 j ≠ x) n) % 4 ≠ 3 :=
      (hp _).mp hmem
    have h1 := Nat.div_add_mod (Nat.nth (fun x => ∀ j, P3856650081630916436.f1 j ≠ x) n) 4
    have h2 := Nat.div_add_mod n 3
    have hlt1 : (Nat.nth (fun x => ∀ j, P3856650081630916436.f1 j ≠ x) n) % 4 < 4 :=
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
  have ha : P3856650081630916436.a n = n + n / 3 + n := by
    simp only [P3856650081630916436.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    rw [hn_th n]
  have hA : A047349 (n + 1) = ⌊(n : ℚ) / 3⌋ + 2 * (n : ℤ) := by
    simp [A047349, A047349.P15323562708383283295.a]
  rw [ha, hA, hfloor n]
  have hdm := Nat.div_add_mod n 3
  have hlt : n % 3 < 3 := Nat.mod_lt _ (by norm_num)
  push_cast
  omega
