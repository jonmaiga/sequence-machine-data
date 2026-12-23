import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[∑[gcd(2, n)+2]-1]` -/
theorem A047381.P7881865754633170239.correct : A047381.P7881865754633170239.Spec := by
  classical
  have hf2 : ∀ j, P7881865754633170239.f2 j = 4 - j % 2 := by
    intro j
    have hj : j % 2 = 0 ∨ j % 2 = 1 := by omega
    simp only [P7881865754633170239.f2, SequenceMachineLib.memo_apply]
    rw [Nat.gcd_rec]
    rcases hj with hj | hj <;> rw [hj] <;> decide
  have hf1 : ∀ j, P7881865754633170239.f1 j = ((7 * (j / 2) + 3 + 3 * (j % 2) : ℕ) : ℤ) := by
    intro j
    induction j with
    | zero =>
      simp [P7881865754633170239.f1, SequenceMachineLib.memo_apply, hf2 0]
    | succ n ih =>
      have ih' := ih
      simp only [P7881865754633170239.f1, SequenceMachineLib.memo_apply] at ih'
      simp only [P7881865754633170239.f1, SequenceMachineLib.memo_apply]
      rw [Finset.sum_range_succ, hf2 (n + 1)]
      omega
  have hp : ∀ x : ℕ, (∀ j, P7881865754633170239.f1 j ≠ (x : ℤ)) ↔ x % 7 ≠ 3 ∧ x % 7 ≠ 6 := by
    intro x
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · intro hx
        apply h (2 * (x / 7))
        rw [hf1]
        have hd : (2 * (x / 7)) / 2 = x / 7 := by omega
        have hm : (2 * (x / 7)) % 2 = 0 := by omega
        rw [hd, hm]
        have h4 := Nat.div_add_mod x 7
        omega
      · intro hx
        apply h (2 * (x / 7) + 1)
        rw [hf1]
        have hd : (2 * (x / 7) + 1) / 2 = x / 7 := by omega
        have hm : (2 * (x / 7) + 1) % 2 = 1 := by omega
        rw [hd, hm]
        have h4 := Nat.div_add_mod x 7
        omega
    · intro h j hj
      have hj2 : j % 2 = 0 ∨ j % 2 = 1 := by omega
      rw [hf1] at hj
      rcases hj2 with hj2 | hj2
      · have hxmod : x % 7 = 3 := by
          rw [hj2] at hj
          omega
        exact h.1 hxmod
      · have hxmod : x % 7 = 6 := by
          rw [hj2] at hj
          omega
        exact h.2 hxmod
  have hcount : ∀ m : ℕ, Nat.count (fun x => ∀ j, P7881865754633170239.f1 j ≠ (x : ℤ)) m = 5 * (m / 7) + (m % 7) - (if 4 ≤ m % 7 then 1 else 0) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      by_cases hm : ∀ j, P7881865754633170239.f1 j ≠ (m : ℤ)
      · rw [if_pos hm]
        have hm7 := (hp m).mp hm
        split_ifs <;> omega
      · rw [if_neg hm]
        have hm7 : m % 7 = 3 ∨ m % 7 = 6 := by
          have hne : ¬ (m % 7 ≠ 3 ∧ m % 7 ≠ 6) := by
            intro hh
            exact hm ((hp m).mpr hh)
          omega
        split_ifs <;> omega
  have hinf : {x : ℕ | ∀ j, P7881865754633170239.f1 j ≠ (x : ℤ)}.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro a
    refine ⟨7 * (a + 1), ?_, by omega⟩
    apply (hp _).mpr
    constructor <;> omega
  have hn_th : ∀ n : ℕ, Nat.nth (fun x => ∀ j, P7881865754633170239.f1 j ≠ (x : ℤ)) n = 7 * (n / 5) + (n % 5) + (if 3 ≤ n % 5 then 1 else 0) := by
    intro n
    have hmem := Nat.nth_mem_of_infinite hinf n
    have hc := Nat.count_nth_of_infinite hinf n
    rw [hcount (Nat.nth (fun x => ∀ j, P7881865754633170239.f1 j ≠ (x : ℤ)) n)] at hc
    have hmem7 := (hp _).mp hmem
    have hyeq := Nat.div_add_mod (Nat.nth (fun x => ∀ j, P7881865754633170239.f1 j ≠ (x : ℤ)) n) 7
    have hneq := Nat.div_add_mod n 5
    have hy7lt : Nat.nth (fun x => ∀ j, P7881865754633170239.f1 j ≠ (x : ℤ)) n % 7 < 7 := Nat.mod_lt _ (by norm_num)
    have hn5lt : n % 5 < 5 := Nat.mod_lt _ (by norm_num)
    split_ifs at hc ⊢ <;> omega
  have hseq : ∀ n : ℕ, P14519443007112795214.a n = ((7 * (n / 5) + (n % 5) + (if 3 ≤ n % 5 then 1 else 0) : ℕ) : ℤ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 6
      · unfold P14519443007112795214.a
        rw [SequenceMachineLib.rec_of_lt _ _ (show n < ([0, 1, 2, 4, 5, 7] : List ℤ).length from hn)]
        interval_cases n <;> norm_num
      · have hn6 : 6 ≤ n := by omega
        have key : P14519443007112795214.a n = P14519443007112795214.a (n - 1) + P14519443007112795214.a (n - 5) - P14519443007112795214.a (n - 6) := by
          unfold P14519443007112795214.a
          rw [SequenceMachineLib.rec_of_le _ _ (show ([0, 1, 2, 4, 5, 7] : List ℤ).length ≤ n from hn6)]
          simp only []
          rw [if_pos (show n - 1 < n by omega), if_pos (show n - 5 < n by omega), if_pos (show n - 6 < n by omega)]
        rw [key, ih (n - 1) (by omega), ih (n - 5) (by omega), ih (n - 6) (by omega)]
        have hr : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
        rcases hr with hr | hr | hr | hr | hr <;> push_cast <;> split_ifs <;> omega
  intro n
  have ha : P7881865754633170239.a n = 7 * (n / 5) + (n % 5) + (if 3 ≤ n % 5 then 1 else 0) := by
    simp only [P7881865754633170239.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    exact hn_th n
  rw [ha]
  exact (hseq n).symm
