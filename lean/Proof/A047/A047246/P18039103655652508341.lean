import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[2*or(1, n)+n+2]` -/
theorem A047246.P18039103655652508341.correct : A047246.P18039103655652508341.Spec := by
  classical
  have hlor : ∀ j : ℕ, Nat.lor 1 j = 2 * (j / 2) + 1 := by
    intro j
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      have ht : Nat.testBit (2 * (j / 2) + 1) 0 = true := by
        have h := Nat.testBit_mod_two_pow (2 * (j / 2) + 1) 1 0
        have hm : (2 * (j / 2) + 1) % 2 = 1 := by omega
        simpa [hm] using h.symm
      simp [Nat.testBit_lor, ht]
    | succ i =>
      have h10 : Nat.testBit 1 (Nat.succ i) = false := by
        have hh := Nat.testBit_two_pow_of_ne (n := 0) (m := Nat.succ i) (by omega)
        simpa using hh
      have hdiv : (2 * (j / 2) + 1) / 2 = j / 2 := by omega
      show ((1 : ℕ) ||| j).testBit (Nat.succ i) = (2 * (j / 2) + 1).testBit (Nat.succ i)
      rw [Nat.testBit_lor]
      simp [Nat.testBit_succ, hdiv, h10]
  have hf1 : ∀ j, A047246.P18039103655652508341.f1 j =
      6 * (j / 2) + (j % 2) + 4 := by
    intro j
    simp only [A047246.P18039103655652508341.f1, SequenceMachineLib.memo_apply, hlor]
    omega
  have hp : ∀ x : ℕ, (∀ j, A047246.P18039103655652508341.f1 j ≠ x) ↔
      x % 6 = 0 ∨ x % 6 = 1 ∨ x % 6 = 2 ∨ x % 6 = 3 := by
    intro x
    constructor
    · intro h
      have hx_cases : x % 6 = 0 ∨ x % 6 = 1 ∨ x % 6 = 2 ∨ x % 6 = 3 ∨
          x % 6 = 4 ∨ x % 6 = 5 := by omega
      rcases hx_cases with hx | hx | hx | hx | hx | hx
      · exact Or.inl hx
      · exact Or.inr (Or.inl hx)
      · exact Or.inr (Or.inr (Or.inl hx))
      · exact Or.inr (Or.inr (Or.inr hx))
      · exfalso
        apply h (2 * (x / 6))
        rw [hf1]
        omega
      · exfalso
        apply h (2 * (x / 6) + 1)
        rw [hf1]
        omega
    · intro hx j hj
      rw [hf1] at hj
      rcases hx with hx | hx | hx | hx <;> omega
  have hcount : ∀ m : ℕ,
      Nat.count (fun x => ∀ j, A047246.P18039103655652508341.f1 j ≠ x) m =
        4 * (m / 6) + min (m % 6) 4 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      by_cases hm : ∀ j, A047246.P18039103655652508341.f1 j ≠ m
      · rw [if_pos hm]
        have hm6 := (hp m).mp hm
        omega
      · rw [if_neg hm]
        have hm6 : m % 6 = 4 ∨ m % 6 = 5 := by
          have hnot : ¬ (m % 6 = 0 ∨ m % 6 = 1 ∨ m % 6 = 2 ∨ m % 6 = 3) := by
            intro hh
            exact hm ((hp m).mpr hh)
          omega
        omega
  have hinf : {x : ℕ | ∀ j, A047246.P18039103655652508341.f1 j ≠ x}.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro a
    refine ⟨6 * (a + 1), ?_, by omega⟩
    apply (hp _).mpr
    exact Or.inl (by omega)
  have hn_th : ∀ n : ℕ,
      Nat.nth (fun x => ∀ j, A047246.P18039103655652508341.f1 j ≠ x) n =
        6 * (n / 4) + (n % 4) := by
    intro n
    have hmem := Nat.nth_mem_of_infinite hinf n
    have hc := Nat.count_nth_of_infinite hinf n
    rw [hcount (Nat.nth (fun x => ∀ j, A047246.P18039103655652508341.f1 j ≠ x) n)] at hc
    have hmem6 := (hp _).mp hmem
    have h1 := Nat.div_add_mod
      (Nat.nth (fun x => ∀ j, A047246.P18039103655652508341.f1 j ≠ x) n) 6
    have h2 := Nat.div_add_mod
      (Nat.nth (fun x => ∀ j, A047246.P18039103655652508341.f1 j ≠ x) n) 4
    have h3 := Nat.div_add_mod n 4
    have h4 := Nat.div_add_mod n 6
    have hlt1 : Nat.nth (fun x => ∀ j, A047246.P18039103655652508341.f1 j ≠ x) n % 6 < 6 :=
      Nat.mod_lt _ (by norm_num)
    have hlt2 : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
    omega
  have hseq : ∀ n : ℕ, A047246.P8842605921146798613.a n =
      6 * (n / 4) + (n % 4) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 4
      · unfold A047246.P8842605921146798613.a
        rw [SequenceMachineLib.rec_of_lt _ _
          (show n < ([0, 1, 2, 3] : List ℕ).length from hn)]
        interval_cases n <;> norm_num
      · have hn4 : 4 ≤ n := by omega
        have key : A047246.P8842605921146798613.a n =
            A047246.P8842605921146798613.a (n - 4) + 6 := by
          unfold A047246.P8842605921146798613.a
          rw [SequenceMachineLib.rec_of_le _ _
            (show ([0, 1, 2, 3] : List ℕ).length ≤ n from hn4)]
          simp only []
          rw [if_pos (show n - 4 < n by omega)]
        rw [key, ih (n - 4) (by omega)]
        omega
  intro n
  have ha : A047246.P18039103655652508341.a n = 6 * (n / 4) + (n % 4) := by
    simp only [A047246.P18039103655652508341.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
    exact hn_th n
  rw [ha]
  have hA : A047246 (n + 1) = (A047246.P8842605921146798613.a n : ℤ) := by
    simp [A047246]
  rw [hA, hseq n]
