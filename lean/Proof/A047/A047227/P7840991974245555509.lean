import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[∑[5^and(1, n)]-1]` -/
theorem A047227.P7840991974245555509.correct : A047227.P7840991974245555509.Spec := by
  classical
  have hland1 : ∀ y : ℕ, Nat.land 1 y = y % 2 := by
    intro y
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i = 0
    · subst hi
      have h1 : Nat.testBit 1 0 = true := by decide
      have hm : y % 2 = 0 ∨ y % 2 = 1 := by omega
      rcases hm with hm | hm
      · have hy : Nat.testBit y 0 = false := by simp [Nat.testBit, Nat.bodd, hm]
        have h2 : Nat.testBit (y % 2) 0 = false := by simp [Nat.testBit, hm]
        simp [Nat.testBit_land, h1, hy, h2]
      · have hy : Nat.testBit y 0 = true := by simp [Nat.testBit, Nat.bodd, hm]
        have h2 : Nat.testBit (y % 2) 0 = true := by simp [Nat.testBit, hm]
        simp [Nat.testBit_land, h1, hy, h2]
    · have h1 : Nat.testBit 1 i = false := by
        obtain ⟨k, rfl⟩ : ∃ k, i = 1 + k := ⟨i - 1, by omega⟩
        have hs : (1 : ℕ) >>> (1 + k) = 0 := by
          rw [Nat.shiftRight_add, show (1 : ℕ) >>> 1 = 0 from rfl]
          simp
        simp [Nat.testBit, hs]
      have h2 : Nat.testBit (y % 2) i = false := by
        have hm : y % 2 = 0 ∨ y % 2 = 1 := by omega
        rcases hm with hm | hm
        · rw [hm]
          simp [Nat.testBit]
        · rw [hm]
          exact h1
      simp [Nat.testBit_land, h1, h2]
  have hf2 : ∀ j : ℕ, P7840991974245555509.f2 j = 1 + 4 * (j % 2) := by
    intro j
    simp only [P7840991974245555509.f2, SequenceMachineLib.memo_apply]
    rw [hland1 j]
    have hm : j % 2 = 0 ∨ j % 2 = 1 := by omega
    rcases hm with hm | hm <;> simp [hm]
  have hsum : ∀ n : ℕ, (∑ j ∈ Finset.range (n + 1), P7840991974245555509.f2 j) =
      6 * (n / 2) + 5 * (n % 2) + 1 := by
    intro n
    induction n with
    | zero => simp [hf2]
    | succ n IH =>
      rw [Finset.sum_range_succ, IH, hf2 (n + 1)]
      omega
  have hf1 : ∀ j : ℕ, P7840991974245555509.f1 j =
      ((6 * (j / 2) + 5 * (j % 2) : ℕ) : ℤ) := by
    intro j
    simp only [P7840991974245555509.f1, SequenceMachineLib.memo_apply]
    rw [hsum j]
    push_cast
    ring
  have hp_iff : ∀ x : ℕ, (∀ j, P7840991974245555509.f1 j ≠ (x : ℤ)) ↔
      x % 6 = 1 ∨ x % 6 = 2 ∨ x % 6 = 3 ∨ x % 6 = 4 := by
    intro x
    constructor
    · intro hP
      by_contra hcon
      push_neg at hcon
      have hcomp : x % 6 = 0 ∨ x % 6 = 5 := by omega
      rcases hcomp with h | h
      · exact hP (2 * (x / 6)) (by rw [hf1 (2 * (x / 6))]; push_cast; omega)
      · exact hP (2 * (x / 6) + 1) (by rw [hf1 (2 * (x / 6) + 1)]; push_cast; omega)
    · intro hres j hj
      rw [hf1 j] at hj
      have hnat : 6 * (j / 2) + 5 * (j % 2) = x := by exact_mod_cast hj
      have hj2 : j % 2 = 0 ∨ j % 2 = 1 := by omega
      rcases hj2 with hj2 | hj2 <;> rcases hres with hr | hr | hr | hr <;> omega
  have hcount : ∀ m : ℕ, Nat.count (fun x => ∀ j, P7840991974245555509.f1 j ≠ (x : ℤ)) m =
      4 * (m / 6) + ((m % 6) - 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m IH =>
      rw [Nat.count_succ, IH]
      by_cases hm : ∀ j, P7840991974245555509.f1 j ≠ (m : ℤ)
      · rw [if_pos hm]
        have hr := (hp_iff m).mp hm
        rcases hr with hr | hr | hr | hr <;> omega
      · rw [if_neg hm]
        have hnr : ¬ (m % 6 = 1 ∨ m % 6 = 2 ∨ m % 6 = 3 ∨ m % 6 = 4) :=
          fun hr => hm ((hp_iff m).mpr hr)
        have hcomp : m % 6 = 0 ∨ m % 6 = 5 := by omega
        rcases hcomp with hr | hr <;> omega
  have hnth : ∀ n : ℕ, Nat.nth (fun x => ∀ j, P7840991974245555509.f1 j ≠ (x : ℤ)) n =
      6 * (n / 4) + 1 + n % 4 := by
    intro n
    have hCmod : (6 * (n / 4) + 1 + n % 4) % 6 = 1 + n % 4 := by omega
    have hCdiv : (6 * (n / 4) + 1 + n % 4) / 6 = n / 4 := by omega
    have hpC : ∀ j, P7840991974245555509.f1 j ≠ ((6 * (n / 4) + 1 + n % 4 : ℕ) : ℤ) := by
      apply (hp_iff _).mpr
      rw [hCmod]
      omega
    have hcountC : Nat.count (fun x => ∀ j, P7840991974245555509.f1 j ≠ (x : ℤ))
        (6 * (n / 4) + 1 + n % 4) = n := by
      rw [hcount, hCdiv, hCmod]
      omega
    have h := Nat.nth_count (p := fun x => ∀ j, P7840991974245555509.f1 j ≠ (x : ℤ)) hpC
    rw [hcountC] at h
    exact h
  have ha_eq : ∀ k : ℕ, P7840991974245555509.a k =
      Nat.nth (fun x => ∀ j, P7840991974245555509.f1 j ≠ (x : ℤ)) k := by
    intro k
    simp only [P7840991974245555509.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
  have hrec : ∀ k : ℕ, 5 ≤ k → A047227.P11666463329436393676.a k =
      A047227.P11666463329436393676.a (k - 1) +
      A047227.P11666463329436393676.a (k - 4) -
      A047227.P11666463329436393676.a (k - 5) := by
    intro k hk
    have hlen : ([1, 2, 3, 4, 7] : List ℤ).length ≤ k := by
      have h5 : ([1, 2, 3, 4, 7] : List ℤ).length = 5 := rfl
      omega
    simp only [A047227.P11666463329436393676.a]
    rw [SequenceMachineLib.rec_of_le _ _ hlen]
    dsimp only
    rw [if_pos (show k - 1 < k by omega), if_pos (show k - 4 < k by omega),
      if_pos (show k - 5 < k by omega)]
  have hseq : ∀ k : ℕ, A047227.P11666463329436393676.a k =
      ((6 * (k / 4) + 1 + k % 4 : ℕ) : ℤ) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k IH =>
      by_cases hk : k < 5
      · interval_cases k <;> norm_num [A047227.P11666463329436393676.a,
          SequenceMachineLib.rec_of_lt]
      · have hk5 : 5 ≤ k := by omega
        rw [hrec k hk5, IH (k - 1) (by omega), IH (k - 4) (by omega), IH (k - 5) (by omega)]
        push_cast
        omega
  intro n
  have hA : A047227 (n + 1) = A047227.P11666463329436393676.a n := by
    simp [A047227]
  rw [ha_eq n, hnth n, hA, hseq n]
