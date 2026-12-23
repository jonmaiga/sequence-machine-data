import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `(comp[or(4, n)]+n)/2` -/
theorem A047246.P8635022204148744195.correct : A047246.P8635022204148744195.Spec := by
  classical
  have hf1 : ∀ j, P8635022204148744195.f1 j = Nat.lor 4 j := by
    intro j
    simp [P8635022204148744195.f1]
  have hp : ∀ x : ℕ, (∀ j, P8635022204148744195.f1 j ≠ x) ↔
      x % 8 = 0 ∨ x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 := by
    intro x
    have hmod : Nat.testBit x 2 = Nat.testBit (x % 8) 2 := by
      have h := Nat.testBit_mod_two_pow x 3 2
      simpa using h.symm
    have htest : Nat.testBit x 2 = false ↔
        x % 8 = 0 ∨ x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 := by
      rw [hmod]
      have hrx : x % 8 = 0 ∨ x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 ∨
          x % 8 = 4 ∨ x % 8 = 5 ∨ x % 8 = 6 ∨ x % 8 = 7 := by omega
      rcases hrx with hrx | hrx | hrx | hrx | hrx | hrx | hrx | hrx
      · rw [hrx]
        decide
      · rw [hrx]
        decide
      · rw [hrx]
        decide
      · rw [hrx]
        decide
      · rw [hrx]
        decide
      · rw [hrx]
        decide
      · rw [hrx]
        decide
      · rw [hrx]
        decide
    rw [← htest]
    constructor
    · intro h
      cases ht : Nat.testBit x 2 with
      | false => rfl
      | true =>
        exfalso
        apply h x
        rw [hf1]
        have h21 : Nat.testBit 4 2 = true := by decide
        apply Nat.eq_of_testBit_eq
        intro i
        show (4 ||| x).testBit i = x.testBit i
        rw [Nat.testBit_lor]
        by_cases hi : i = 2
        · subst hi
          simp [ht, h21]
        · have h2i : Nat.testBit 4 i = false := by
            have hh := Nat.testBit_two_pow_of_ne (n := 2) (m := i) (by omega)
            simpa using hh
          simp [h2i]
    · intro ht j hj
      rw [hf1] at hj
      have h21 : Nat.testBit 4 2 = true := by decide
      have h1 : Nat.testBit (Nat.lor 4 j) 2 = true := by
        show (4 ||| j).testBit 2 = true
        rw [Nat.testBit_lor]
        simp [h21]
      have h2 : Nat.testBit (Nat.lor 4 j) 2 = false := by
        rw [hj]
        exact ht
      rw [h1] at h2
      simp at h2
  have hcount : ∀ m : ℕ, Nat.count (fun x => ∀ j, P8635022204148744195.f1 j ≠ x) m =
      4 * (m / 8) + min (m % 8) 4 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      by_cases hm : ∀ j, P8635022204148744195.f1 j ≠ m
      · rw [if_pos hm]
        have hm4 := (hp m).mp hm
        omega
      · rw [if_neg hm]
        have hm4 : m % 8 = 4 ∨ m % 8 = 5 ∨ m % 8 = 6 ∨ m % 8 = 7 := by
          have hnot : ¬ (m % 8 = 0 ∨ m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3) := by
            intro hh
            exact hm ((hp m).mpr hh)
          omega
        omega
  have hinf : {x : ℕ | ∀ j, P8635022204148744195.f1 j ≠ x}.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro a
    refine ⟨8 * (a + 1), ?_, by omega⟩
    apply (hp _).mpr
    refine Or.inl ?_
    omega
  have hn_th : ∀ n : ℕ, Nat.nth (fun x => ∀ j, P8635022204148744195.f1 j ≠ x) n =
      8 * (n / 4) + (n % 4) := by
    intro n
    have hmem := Nat.nth_mem_of_infinite hinf n
    have hc := Nat.count_nth_of_infinite hinf n
    rw [hcount (Nat.nth (fun x => ∀ j, P8635022204148744195.f1 j ≠ x) n)] at hc
    have hmem4 := (hp _).mp hmem
    have h1 := Nat.div_add_mod (Nat.nth (fun x => ∀ j, P8635022204148744195.f1 j ≠ x) n) 8
    have h3 := Nat.div_add_mod n 4
    have hlt1 : Nat.nth (fun x => ∀ j, P8635022204148744195.f1 j ≠ x) n % 8 < 8 :=
      Nat.mod_lt _ (by norm_num)
    have hlt2 : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
    rcases hmem4 with hm | hm | hm | hm
    · have hmin : min ((Nat.nth (fun x => ∀ j, P8635022204148744195.f1 j ≠ x) n) % 8) 4 = 0 := by
        simp [hm]
      omega
    · have hmin : min ((Nat.nth (fun x => ∀ j, P8635022204148744195.f1 j ≠ x) n) % 8) 4 = 1 := by
        simp [hm]
      omega
    · have hmin : min ((Nat.nth (fun x => ∀ j, P8635022204148744195.f1 j ≠ x) n) % 8) 4 = 2 := by
        simp [hm]
      omega
    · have hmin : min ((Nat.nth (fun x => ∀ j, P8635022204148744195.f1 j ≠ x) n) % 8) 4 = 3 := by
        simp [hm]
      omega
  have hb_small : ∀ n, n < 4 → A047246.P8842605921146798613.a n = n := by
    intro n hn
    interval_cases n
    · have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 1, 2, 3]
        (fun n a => a (n - 4) + 6) (n := 0) (by decide)
      simpa [A047246.P8842605921146798613.a] using h
    · have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 1, 2, 3]
        (fun n a => a (n - 4) + 6) (n := 1) (by decide)
      simpa [A047246.P8842605921146798613.a] using h
    · have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 1, 2, 3]
        (fun n a => a (n - 4) + 6) (n := 2) (by decide)
      simpa [A047246.P8842605921146798613.a] using h
    · have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 1, 2, 3]
        (fun n a => a (n - 4) + 6) (n := 3) (by decide)
      simpa [A047246.P8842605921146798613.a] using h
  have hb_step : ∀ n, 4 ≤ n →
      A047246.P8842605921146798613.a n = A047246.P8842605921146798613.a (n - 4) + 6 := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le (α := ℕ) [0, 1, 2, 3]
      (fun n a => a (n - 4) + 6) (n := n) (by simpa using hn)
    have hlt : n - 4 < n := by omega
    simpa [A047246.P8842605921146798613.a, hlt] using h
  have hb : ∀ n, A047246.P8842605921146798613.a n = 6 * (n / 4) + (n % 4) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 4
      · rw [hb_small n hn]
        omega
      · have hn4 : 4 ≤ n := by omega
        rw [hb_step n hn4, ih (n - 4) (by omega)]
        omega
  intro n
  have h1 : (A047246 (n + 1) : ℚ) =
      ((A047246.P8842605921146798613.a n : ℕ) : ℚ) := by
    simp [A047246]
  have hRHS : (A047246 (n + 1) : ℚ) =
      ((6 * (n / 4) + (n % 4) : ℕ) : ℚ) := by
    rw [h1, hb n]
  have hdm := Nat.div_add_mod n 4
  have hdmQ : (4 : ℚ) * ((n / 4 : ℕ) : ℚ) + ((n % 4 : ℕ) : ℚ) = (n : ℚ) := by
    have h := congrArg (fun x : ℕ => (x : ℚ)) hdm
    push_cast at h
    linarith
  simp only [P8635022204148744195.a, SequenceMachineLib.memo_apply,
    SequenceMachineLib.nth_eq]
  rw [hn_th n, hRHS]
  push_cast
  linarith
