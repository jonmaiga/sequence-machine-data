import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `or(1, comp[or(3, n)])+n` -/
theorem A047387.P16581090204405828276.correct : A047387.P16581090204405828276.Spec := by
  classical
  have hf1 : ∀ j, P16581090204405828276.f1 j = Nat.lor 3 j := by
    intro j
    simp [P16581090204405828276.f1]
  have ht0 : ∀ n : ℕ, Nat.testBit n 0 = Nat.testBit (n % 4) 0 := by
    intro n
    have h := Nat.testBit_mod_two_pow n 2 0
    simpa using h.symm
  have ht1 : ∀ n : ℕ, Nat.testBit n 1 = Nat.testBit (n % 4) 1 := by
    intro n
    have h := Nat.testBit_mod_two_pow n 2 1
    simpa using h.symm
  have htb0 : ∀ n : ℕ, Nat.testBit n 0 = Nat.testBit (n % 2) 0 := by
    intro n
    have h := Nat.testBit_mod_two_pow n 1 0
    simpa using h.symm
  have htb0_true : ∀ n : ℕ, n % 2 = 1 → Nat.testBit n 0 = true := by
    intro n hn
    rw [htb0 n, hn]
    decide
  have htb3_false : ∀ i : ℕ, 2 ≤ i → Nat.testBit 3 i = false := by
    intro i hi
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
    show Nat.testBit 3 (j + 1 + 1) = false
    simp [Nat.testBit_succ]
  have h30 : Nat.testBit 3 0 = true := by decide
  have h31 : Nat.testBit 3 1 = true := by decide
  have hlor3_self : ∀ x : ℕ, x % 4 = 3 → Nat.lor 3 x = x := by
    intro x hx
    have hx0 : Nat.testBit x 0 = true := by
      rw [ht0 x, hx]
      decide
    have hx1 : Nat.testBit x 1 = true := by
      rw [ht1 x, hx]
      decide
    apply Nat.eq_of_testBit_eq
    intro i
    show Nat.testBit (3 ||| x) i = Nat.testBit x i
    rw [Nat.testBit_lor]
    by_cases hi0 : i = 0
    · subst hi0
      simp [h30, hx0]
    · by_cases hi1 : i = 1
      · subst hi1
        simp [h31, hx1]
      · have hi2 : 2 ≤ i := by omega
        simp [htb3_false i hi2]
  have hlor1_even : ∀ y : ℕ, y % 2 = 0 → Nat.lor 1 y = y + 1 := by
    intro y hy
    apply Nat.eq_of_testBit_eq
    intro i
    show Nat.testBit (1 ||| y) i = Nat.testBit (y + 1) i
    rw [Nat.testBit_lor]
    cases i with
    | zero =>
      have ht : Nat.testBit (y + 1) 0 = true := htb0_true _ (by omega)
      simp [ht]
    | succ j =>
      have hdiv : (y + 1) / 2 = y / 2 := by omega
      simp [Nat.testBit_succ, hdiv]
  have hlor1_odd : ∀ y : ℕ, y % 2 = 1 → Nat.lor 1 y = y := by
    intro y hy
    apply Nat.eq_of_testBit_eq
    intro i
    show Nat.testBit (1 ||| y) i = Nat.testBit y i
    rw [Nat.testBit_lor]
    cases i with
    | zero =>
      have ht : Nat.testBit y 0 = true := htb0_true y hy
      simp [ht]
    | succ j =>
      simp [Nat.testBit_succ]
  have hp : ∀ x : ℕ, (∀ j, P16581090204405828276.f1 j ≠ x) ↔ x % 4 ≠ 3 := by
    intro x
    constructor
    · intro h hx3
      apply h x
      rw [hf1 x]
      exact hlor3_self x hx3
    · intro hx j hj
      rw [hf1 j] at hj
      have hb0 : Nat.testBit x 0 = true := by
        rw [← hj]
        show Nat.testBit (3 ||| j) 0 = true
        rw [Nat.testBit_lor]
        simp [h30]
      have hb1 : Nat.testBit x 1 = true := by
        rw [← hj]
        show Nat.testBit (3 ||| j) 1 = true
        rw [Nat.testBit_lor]
        simp [h31]
      apply hx
      have hm0 : Nat.testBit (x % 4) 0 = true := by
        rw [← ht0 x]
        exact hb0
      have hm1 : Nat.testBit (x % 4) 1 = true := by
        rw [← ht1 x]
        exact hb1
      have hr : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by
        have hlt := Nat.mod_lt x (show 0 < 4 by norm_num)
        omega
      rcases hr with hr | hr | hr | hr
      · rw [hr] at hm0
        exact absurd hm0 (by decide)
      · rw [hr] at hm1
        exact absurd hm1 (by decide)
      · rw [hr] at hm0
        exact absurd hm0 (by decide)
      · exact hr
  have hcount : ∀ m : ℕ, Nat.count (fun x => ∀ j, P16581090204405828276.f1 j ≠ x) m =
      3 * (m / 4) + m % 4 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      by_cases hm : ∀ j, P16581090204405828276.f1 j ≠ m
      · rw [if_pos hm]
        have hm4 : m % 4 ≠ 3 := (hp m).mp hm
        omega
      · rw [if_neg hm]
        have hm4 : m % 4 = 3 := by
          by_contra hne
          exact hm ((hp m).mpr hne)
        omega
  have hinf : {x : ℕ | ∀ j, P16581090204405828276.f1 j ≠ x}.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro a
    refine ⟨4 * (a + 1) + 1, ?_, by omega⟩
    apply (hp _).mpr
    omega
  have hn_th : ∀ n : ℕ, Nat.nth (fun x => ∀ j, P16581090204405828276.f1 j ≠ x) n =
      4 * (n / 3) + (n % 3) := by
    intro n
    have hmem := Nat.nth_mem_of_infinite hinf n
    have hc := Nat.count_nth_of_infinite hinf n
    rw [hcount _] at hc
    have hmem4 : (Nat.nth (fun x => ∀ j, P16581090204405828276.f1 j ≠ x) n) % 4 ≠ 3 :=
      (hp _).mp hmem
    omega
  have ha_eq : ∀ n : ℕ, P16581090204405828276.a n =
      Nat.lor 1 (4 * (n / 3) + (n % 3)) + n := by
    intro n
    simp only [P16581090204405828276.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    rw [hn_th n]
  have ha_cases : ∀ n : ℕ, P16581090204405828276.a n =
      if n % 3 = 1 then 7 * (n / 3) + 2 else 7 * (n / 3) + 2 * (n % 3) + 1 := by
    intro n
    have hr : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by
      have hlt := Nat.mod_lt n (show 0 < 3 by norm_num)
      omega
    rcases hr with hr | hr | hr
    · have heven : (4 * (n / 3) + n % 3) % 2 = 0 := by omega
      rw [ha_eq n, hlor1_even _ heven, if_neg (by omega)]
      omega
    · have hodd : (4 * (n / 3) + n % 3) % 2 = 1 := by omega
      rw [ha_eq n, hlor1_odd _ hodd, if_pos hr]
      omega
    · have heven : (4 * (n / 3) + n % 3) % 2 = 0 := by omega
      rw [ha_eq n, hlor1_even _ heven, if_neg (by omega)]
      omega
  have hb0 : A047387.P11567559832869142688.a 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [1, 2, 5, 8]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by decide)
    simpa [A047387.P11567559832869142688.a] using h
  have hb1 : A047387.P11567559832869142688.a 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [1, 2, 5, 8]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by decide)
    simpa [A047387.P11567559832869142688.a] using h
  have hb2 : A047387.P11567559832869142688.a 2 = 5 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [1, 2, 5, 8]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by decide)
    simpa [A047387.P11567559832869142688.a] using h
  have hb3 : A047387.P11567559832869142688.a 3 = 8 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [1, 2, 5, 8]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by decide)
    simpa [A047387.P11567559832869142688.a] using h
  have hb_step : ∀ n : ℕ, 4 ≤ n →
      A047387.P11567559832869142688.a n =
      A047387.P11567559832869142688.a (n - 1) +
      A047387.P11567559832869142688.a (n - 3) -
      A047387.P11567559832869142688.a (n - 4) := by
    intro n hn
    simp only [A047387.P11567559832869142688.a]
    rw [SequenceMachineLib.rec_of_le (α := ℤ) [1, 2, 5, 8]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := n) (by simpa using hn)]
    simp only []
    rw [if_pos (show n - 1 < n by omega), if_pos (show n - 3 < n by omega),
      if_pos (show n - 4 < n by omega)]
  have hbF : ∀ n : ℕ, A047387.P11567559832869142688.a n =
      ((if n % 3 = 1 then 7 * (n / 3) + 2 else 7 * (n / 3) + 2 * (n % 3) + 1 : ℕ) : ℤ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn4 : n < 4
      · interval_cases n <;> simp [hb0, hb1, hb2, hb3]
      · have hn : 4 ≤ n := by omega
        rw [hb_step n hn, ih (n - 1) (by omega), ih (n - 3) (by omega), ih (n - 4) (by omega)]
        split_ifs <;> push_cast <;> omega
  intro n
  have hA : A047387 (n + 1) = A047387.P11567559832869142688.a n := by
    simp [A047387]
  rw [hA, ha_cases n, hbF n]
