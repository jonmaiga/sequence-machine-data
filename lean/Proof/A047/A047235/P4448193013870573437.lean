import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `record[or(2, n)]+n` -/
theorem A047235.P4448193013870573437.correct : A047235.P4448193013870573437.Spec := by
  have hf1 : ∀ j, P4448193013870573437.f1 j = Nat.lor 2 j := by
    intro j
    simp [P4448193013870573437.f1]
  have hlor01 : ∀ x : ℕ, x % 4 = 0 ∨ x % 4 = 1 → Nat.lor 2 x = x + 2 := by
    intro x hx
    apply Nat.eq_of_testBit_eq
    intro i
    change ((2 : ℕ) ||| x).testBit i = (x + 2).testBit i
    rw [Nat.testBit_lor]
    rcases i with _ | _ | i
    · have ht2 : Nat.testBit 2 0 = false := by decide
      simp [ht2, Nat.testBit_zero, Nat.bodd_add]
    · have ht2 : Nat.testBit 2 (Nat.succ Nat.zero) = true := by decide
      rw [ht2]
      simp only [Bool.true_or]
      have hdi : (x + 2) / 2 = 2 * (x / 4) + 1 := by omega
      simp [Nat.testBit_succ, Nat.testBit_zero, Nat.bodd_add, Nat.bodd_mul, hdi]
    · have ht2 : Nat.testBit 2 (Nat.succ (Nat.succ i)) = false := by
        simp [Nat.testBit_succ]
      rw [ht2]
      simp only [Bool.false_or, Nat.testBit_succ]
      have hdiv : x / 2 / 2 = (x + 2) / 2 / 2 := by omega
      rw [hdiv]
  have hlor23 : ∀ x : ℕ, x % 4 = 2 ∨ x % 4 = 3 → Nat.lor 2 x = x := by
    intro x hx
    apply Nat.eq_of_testBit_eq
    intro i
    change ((2 : ℕ) ||| x).testBit i = x.testBit i
    rw [Nat.testBit_lor]
    rcases i with _ | _ | i
    · have ht2 : Nat.testBit 2 0 = false := by decide
      simp [ht2]
    · have ht2 : Nat.testBit 2 (Nat.succ Nat.zero) = true := by decide
      rw [ht2]
      simp only [Bool.true_or]
      have hdi : x / 2 = 2 * (x / 4) + 1 := by omega
      simp [Nat.testBit_succ, Nat.testBit_zero, Nat.bodd_add, Nat.bodd_mul, hdi]
    · have ht2 : Nat.testBit 2 (Nat.succ (Nat.succ i)) = false := by
        simp [Nat.testBit_succ]
      rw [ht2]
      simp only [Bool.false_or]
  have hlor_le : ∀ x : ℕ, Nat.lor 2 x ≤ x + 2 := by
    intro x
    have hr : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
    rcases hr with hr | hr | hr | hr
    · rw [hlor01 x (Or.inl hr)]
    · rw [hlor01 x (Or.inr hr)]
    · rw [hlor23 x (Or.inl hr)]; omega
    · rw [hlor23 x (Or.inr hr)]; omega
  have hp : ∀ j : ℕ, (∀ l < j, P4448193013870573437.f1 l < P4448193013870573437.f1 j) ↔
      j % 4 = 0 ∨ j % 4 = 1 := by
    intro j
    constructor
    · intro hj
      have hr : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
      rcases hr with hr | hr | hr | hr
      · exact Or.inl hr
      · exact Or.inr hr
      · exfalso
        have hlt := hj (j - 2) (by omega)
        rw [hf1 (j - 2), hf1 j] at hlt
        have e1 : Nat.lor 2 j = j := hlor23 j (Or.inl hr)
        have e2 : Nat.lor 2 (j - 2) = j := by
          have hm : (j - 2) % 4 = 0 := by omega
          rw [hlor01 (j - 2) (Or.inl hm)]
          omega
        rw [e1, e2] at hlt
        omega
      · exfalso
        have hlt := hj (j - 2) (by omega)
        rw [hf1 (j - 2), hf1 j] at hlt
        have e1 : Nat.lor 2 j = j := hlor23 j (Or.inr hr)
        have e2 : Nat.lor 2 (j - 2) = j := by
          have hm : (j - 2) % 4 = 1 := by omega
          rw [hlor01 (j - 2) (Or.inr hm)]
          omega
        rw [e1, e2] at hlt
        omega
    · intro hj l hl
      rw [hf1 l, hf1 j, hlor01 j hj]
      have hle := hlor_le l
      omega
  have hcount : ∀ m : ℕ, Nat.count (fun j => ∀ l < j, P4448193013870573437.f1 l < P4448193013870573437.f1 j) m =
      2 * (m / 4) + min (m % 4) 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      by_cases hm : ∀ l < m, P4448193013870573437.f1 l < P4448193013870573437.f1 m
      · rw [if_pos hm]
        have hm4 := (hp m).mp hm
        omega
      · rw [if_neg hm]
        have hnot : ¬ (m % 4 = 0 ∨ m % 4 = 1) := by
          intro hh
          exact hm ((hp m).mpr hh)
        have hr : m % 4 < 4 := Nat.mod_lt _ (by norm_num)
        omega
  have hinf : {x : ℕ | ∀ l < x, P4448193013870573437.f1 l < P4448193013870573437.f1 x}.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro a
    refine ⟨4 * (a + 1), ?_, by omega⟩
    show ∀ l < 4 * (a + 1), P4448193013870573437.f1 l < P4448193013870573437.f1 (4 * (a + 1))
    apply (hp _).mpr
    exact Or.inl (by omega)
  have hn_th : ∀ n : ℕ, Nat.nth (fun j => ∀ l < j, P4448193013870573437.f1 l < P4448193013870573437.f1 j) n =
      4 * (n / 2) + (n % 2) := by
    intro n
    have hmem := Nat.nth_mem_of_infinite hinf n
    have hc := Nat.count_nth_of_infinite hinf n
    rw [hcount (Nat.nth (fun j => ∀ l < j, P4448193013870573437.f1 l < P4448193013870573437.f1 j) n)] at hc
    have hmem4 := (hp _).mp hmem
    have hmin : min (Nat.nth (fun j => ∀ l < j, P4448193013870573437.f1 l < P4448193013870573437.f1 j) n % 4) 2 =
        Nat.nth (fun j => ∀ l < j, P4448193013870573437.f1 l < P4448193013870573437.f1 j) n % 4 := by
      rcases hmem4 with h | h <;> omega
    rw [hmin] at hc
    have h1 := Nat.div_add_mod (Nat.nth (fun j => ∀ l < j, P4448193013870573437.f1 l < P4448193013870573437.f1 j) n) 4
    have h2 := Nat.div_add_mod n 2
    have hlt1 : Nat.nth (fun j => ∀ l < j, P4448193013870573437.f1 l < P4448193013870573437.f1 j) n % 4 < 4 :=
      Nat.mod_lt _ (by norm_num)
    have hlt2 : n % 2 < 2 := Nat.mod_lt _ (by norm_num)
    omega
  have hseq : ∀ n : ℕ, P5560758299185322021.a n =
      ((6 * (n / 2) + 2 * (n % 2) + 2 : ℕ) : ℤ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n = 0
      · subst hn
        have h0 : P5560758299185322021.a 0 = 2 := by
          unfold P5560758299185322021.a
          rw [SequenceMachineLib.rec_of_lt _ _ (show 0 < ([2] : List ℤ).length from by norm_num)]
          simp
        rw [h0]
        norm_num
      · have hn1 : 1 ≤ n := by omega
        have key : P5560758299185322021.a n =
            6 * (n : ℤ) - P5560758299185322021.a (n - 1) := by
          unfold P5560758299185322021.a
          rw [SequenceMachineLib.rec_of_le _ _ (show ([2] : List ℤ).length ≤ n from by simpa using hn1)]
          simp only []
          rw [if_pos (show n - 1 < n by omega)]
        rw [key, ih (n - 1) (by omega)]
        push_cast
        have hnm := Nat.div_add_mod n 2
        have hnm1 := Nat.div_add_mod (n - 1) 2
        have hr1 : n % 2 < 2 := Nat.mod_lt _ (by norm_num)
        have hr2 : (n - 1) % 2 < 2 := Nat.mod_lt _ (by norm_num)
        omega
  intro n
  have hnth := hn_th n
  have hmod : (Nat.nth (fun j => ∀ l < j, P4448193013870573437.f1 l < P4448193013870573437.f1 j) n) % 4 = 0 ∨
      (Nat.nth (fun j => ∀ l < j, P4448193013870573437.f1 l < P4448193013870573437.f1 j) n) % 4 = 1 := by
    rw [hnth]
    have hlt : n % 2 < 2 := Nat.mod_lt _ (by norm_num)
    omega
  have hf : P4448193013870573437.f1 (Nat.nth (fun j => ∀ l < j, P4448193013870573437.f1 l < P4448193013870573437.f1 j) n) =
      Nat.nth (fun j => ∀ l < j, P4448193013870573437.f1 l < P4448193013870573437.f1 j) n + 2 := by
    rw [hf1]
    exact hlor01 _ hmod
  have ha : P4448193013870573437.a n = 4 * (n / 2) + (n % 2) + 2 + n := by
    have h1 : P4448193013870573437.a n =
        P4448193013870573437.f1 (Nat.nth (fun j => ∀ l < j, P4448193013870573437.f1 l < P4448193013870573437.f1 j) n) + n := by
      simp only [P4448193013870573437.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    rw [h1, hf, hnth]
  have hA : A047235 (n + 1) = P5560758299185322021.a n := by simp [A047235]
  rw [hA, hseq n, ha]
  push_cast
  have hnm := Nat.div_add_mod n 2
  omega
