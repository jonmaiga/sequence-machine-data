import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∪[A047341(n+1), A017041(n)]` -/
theorem A047364.P7787183211420908185.correct : A047364.P7787183211420908185.Spec := by
  classical
  intro n
  set p : ℕ → Prop := fun x => (∃ j, P7787183211420908185.f1 j = (x : ℤ)) ∨ ∃ j, P7787183211420908185.f2 j = (x : ℤ) with hpdef
  have hog0 : SequenceMachineLib.ogf [3, 1, 3] [1, -1, -1, 1] 0 = 3 := by
    rw [SequenceMachineLib.ogf_zero]
    decide
  have gd11 : ([1, -1, -1, 1] : List ℤ).getD 1 0 = -1 := by decide
  have gd12 : ([1, -1, -1, 1] : List ℤ).getD 2 0 = -1 := by decide
  have gd13 : ([1, -1, -1, 1] : List ℤ).getD 3 0 = 1 := by decide
  have gn1 : ([3, 1, 3] : List ℤ).getD 1 0 = 1 := by decide
  have gn2 : ([3, 1, 3] : List ℤ).getD 2 0 = 3 := by decide
  have hog1 : SequenceMachineLib.ogf [3, 1, 3] [1, -1, -1, 1] 1 = 4 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hog0, gd11, gn1]
  have hog2 : SequenceMachineLib.ogf [3, 1, 3] [1, -1, -1, 1] 2 = 10 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, hog0, hog1, gd11, gd12, gn2]
  have hOg : ∀ k, SequenceMachineLib.ogf [3, 1, 3] [1, -1, -1, 1] k =
      3 + 7 * ((k / 2 : ℕ) : ℤ) + ((k % 2 : ℕ) : ℤ) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 3
      · interval_cases k <;> simp [hog0, hog1, hog2]
      · have hrec : SequenceMachineLib.ogf [3, 1, 3] [1, -1, -1, 1] k =
            SequenceMachineLib.ogf [3, 1, 3] [1, -1, -1, 1] (k - 1) +
            SequenceMachineLib.ogf [3, 1, 3] [1, -1, -1, 1] (k - 2) -
            SequenceMachineLib.ogf [3, 1, 3] [1, -1, -1, 1] (k - 3) := by
          rw [SequenceMachineLib.ogf_eq_lags [3, 1, 3] [1, -1, -1, 1] k (by simp; omega) (by simp; omega)]
          simp [Finset.sum_range_succ, gd11, gd12, gd13] <;> ring
        rw [hrec, ih (k - 1) (by omega), ih (k - 2) (by omega), ih (k - 3) (by omega)]
        omega
  have hf1 : ∀ j, P7787183211420908185.f1 j =
      3 + 7 * ((j / 2 : ℕ) : ℤ) + ((j % 2 : ℕ) : ℤ) := by
    intro j
    simp [P7787183211420908185.f1, A047341, A047341.P14470691020083253190.a, hOg]
  have hf2 : ∀ j, P7787183211420908185.f2 j = 7 * (j : ℤ) + 5 := by
    intro j
    simp [P7787183211420908185.f2, A017041, A017041.P2403978402019689245.a]
  have hp_form : ∀ x : ℕ, p x ↔
      ∃ t, x = 7 * t + 3 ∨ x = 7 * t + 4 ∨ x = 7 * t + 5 := by
    intro x
    simp only [hpdef]
    constructor
    · rintro (⟨j, hj⟩ | ⟨j, hj⟩)
      · rw [hf1 j] at hj
        by_cases hpar : j % 2 = 0
        · refine ⟨j / 2, Or.inl ?_⟩
          omega
        · have hpar1 : j % 2 = 1 := by omega
          refine ⟨j / 2, Or.inr (Or.inl ?_)⟩
          omega
      · rw [hf2 j] at hj
        refine ⟨j, Or.inr (Or.inr ?_)⟩
        omega
    · rintro ⟨t, rfl | rfl | rfl⟩
      · left
        refine ⟨2 * t, ?_⟩
        have hd : (2 * t) / 2 = t := by omega
        have hm : (2 * t) % 2 = 0 := by omega
        rw [hf1, hd, hm]
        push_cast <;> ring
      · left
        refine ⟨2 * t + 1, ?_⟩
        have hd : (2 * t + 1) / 2 = t := by omega
        have hm : (2 * t + 1) % 2 = 1 := by omega
        rw [hf1, hd, hm]
        push_cast <;> ring
      · right
        refine ⟨t, ?_⟩
        rw [hf2]
        push_cast <;> ring
  have hpT : ∀ k, p (3 + 7 * (k / 3) + k % 3) := by
    intro k
    apply (hp_form _).mpr
    have hk : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases hk with hk | hk | hk
    · exact ⟨k / 3, Or.inl (by omega)⟩
    · exact ⟨k / 3, Or.inr (Or.inl (by omega))⟩
    · exact ⟨k / 3, Or.inr (Or.inr (by omega))⟩
  have hb0 : A047364.P6091633767157942556.a 0 = 3 := by
    have h := SequenceMachineLib.rec_of_lt [(3 : ℤ), 4, 5, 10]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by decide)
    exact h
  have hb1 : A047364.P6091633767157942556.a 1 = 4 := by
    have h := SequenceMachineLib.rec_of_lt [(3 : ℤ), 4, 5, 10]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by decide)
    exact h
  have hb2 : A047364.P6091633767157942556.a 2 = 5 := by
    have h := SequenceMachineLib.rec_of_lt [(3 : ℤ), 4, 5, 10]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by decide)
    exact h
  have hb3 : A047364.P6091633767157942556.a 3 = 10 := by
    have h := SequenceMachineLib.rec_of_lt [(3 : ℤ), 4, 5, 10]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by decide)
    exact h
  have hrecb : ∀ k, 4 ≤ k →
      A047364.P6091633767157942556.a k =
      A047364.P6091633767157942556.a (k - 1) +
      A047364.P6091633767157942556.a (k - 3) -
      A047364.P6091633767157942556.a (k - 4) := by
    intro k hk
    have h := SequenceMachineLib.rec_of_le [(3 : ℤ), 4, 5, 10]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := k) (by simp; omega)
    simpa [A047364.P6091633767157942556.a, show k - 1 < k by omega,
      show k - 3 < k by omega, show k - 4 < k by omega] using h
  have hb : ∀ k, A047364.P6091633767157942556.a k =
      3 + 7 * ((k / 3 : ℕ) : ℤ) + ((k % 3 : ℕ) : ℤ) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 4
      · interval_cases k <;> simp [hb0, hb1, hb2, hb3]
      · rw [hrecb k (by omega), ih (k - 1) (by omega), ih (k - 3) (by omega),
          ih (k - 4) (by omega)]
        omega
  have hTin : Function.Injective (fun k => 3 + 7 * (k / 3) + k % 3) := by
    intro a b hab
    change 3 + 7 * (a / 3) + a % 3 = 3 + 7 * (b / 3) + b % 3 at hab
    omega
  have hinf : {x | p x}.Infinite := by
    have hsub : Set.range (fun k => 3 + 7 * (k / 3) + k % 3) ⊆ {x | p x} := by
      intro x hx
      obtain ⟨k, rfl⟩ := hx
      exact hpT k
    exact (Set.infinite_range_of_injective hTin).mono hsub
  have hn0 : ¬ p 0 := by
    intro h
    obtain ⟨t, ht⟩ := (hp_form 0).mp h
    rcases ht with ht | ht | ht <;> omega
  have hn1' : ¬ p 1 := by
    intro h
    obtain ⟨t, ht⟩ := (hp_form 1).mp h
    rcases ht with ht | ht | ht <;> omega
  have hn2' : ¬ p 2 := by
    intro h
    obtain ⟨t, ht⟩ := (hp_form 2).mp h
    rcases ht with ht | ht | ht <;> omega
  have hcount : ∀ k : ℕ, Nat.count p (3 + 7 * (k / 3) + k % 3) = k := by
    intro k
    have c0 : Nat.count p 0 = 0 := Nat.count_zero p
    have c1 : Nat.count p 1 = 0 := by
      show Nat.count p (0 + 1) = 0
      rw [Nat.count_succ]
      simp [hn0, c0]
    have c2 : Nat.count p 2 = 0 := by
      show Nat.count p (1 + 1) = 0
      rw [Nat.count_succ]
      simp [hn1', c1]
    have c3 : Nat.count p 3 = 0 := by
      show Nat.count p (2 + 1) = 0
      rw [Nat.count_succ]
      simp [hn2', c2]
    induction k with
    | zero => exact c3
    | succ k ih =>
      have hk : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
      rcases hk with hk | hk | hk
      · have e : 3 + 7 * ((k + 1) / 3) + (k + 1) % 3 =
            (3 + 7 * (k / 3) + k % 3) + 1 := by omega
        rw [e]
        simp [Nat.count_succ, hpT k, ih]
      · have e : 3 + 7 * ((k + 1) / 3) + (k + 1) % 3 =
            (3 + 7 * (k / 3) + k % 3) + 1 := by omega
        rw [e]
        simp [Nat.count_succ, hpT k, ih]
      · have e : 3 + 7 * ((k + 1) / 3) + (k + 1) % 3 =
            (3 + 7 * (k / 3) + k % 3) + 5 := by omega
        have hn1 : ¬ p ((3 + 7 * (k / 3) + k % 3) + 1) := by
          intro h
          obtain ⟨t, ht⟩ := (hp_form _).mp h
          rcases ht with ht | ht | ht <;> omega
        have hn2 : ¬ p ((3 + 7 * (k / 3) + k % 3) + 2) := by
          intro h
          obtain ⟨t, ht⟩ := (hp_form _).mp h
          rcases ht with ht | ht | ht <;> omega
        have hn3 : ¬ p ((3 + 7 * (k / 3) + k % 3) + 3) := by
          intro h
          obtain ⟨t, ht⟩ := (hp_form _).mp h
          rcases ht with ht | ht | ht <;> omega
        have hn4 : ¬ p ((3 + 7 * (k / 3) + k % 3) + 4) := by
          intro h
          obtain ⟨t, ht⟩ := (hp_form _).mp h
          rcases ht with ht | ht | ht <;> omega
        have s1 : Nat.count p ((3 + 7 * (k / 3) + k % 3) + 1) = k + 1 := by
          simp [Nat.count_succ, hpT k, ih]
        have s2 : Nat.count p ((3 + 7 * (k / 3) + k % 3) + 2) = k + 1 := by
          have e2 : (3 + 7 * (k / 3) + k % 3) + 2 =
              ((3 + 7 * (k / 3) + k % 3) + 1) + 1 := by omega
          rw [e2]
          simp [Nat.count_succ, hpT k, ih, hn1, s1]
        have s3 : Nat.count p ((3 + 7 * (k / 3) + k % 3) + 3) = k + 1 := by
          have e3 : (3 + 7 * (k / 3) + k % 3) + 3 =
              ((3 + 7 * (k / 3) + k % 3) + 2) + 1 := by omega
          rw [e3]
          simp [Nat.count_succ, hpT k, ih, hn1, hn2, s2]
        have s4 : Nat.count p ((3 + 7 * (k / 3) + k % 3) + 4) = k + 1 := by
          have e4 : (3 + 7 * (k / 3) + k % 3) + 4 =
              ((3 + 7 * (k / 3) + k % 3) + 3) + 1 := by omega
          rw [e4]
          simp [Nat.count_succ, hpT k, ih, hn1, hn2, hn3, s3]
        have s5 : Nat.count p ((3 + 7 * (k / 3) + k % 3) + 5) = k + 1 := by
          have e5 : (3 + 7 * (k / 3) + k % 3) + 5 =
              ((3 + 7 * (k / 3) + k % 3) + 4) + 1 := by omega
          rw [e5]
          simp [Nat.count_succ, hpT k, ih, hn1, hn2, hn3, hn4, s4]
        rw [e]
        exact s5
  have hntheq : ∀ k : ℕ, Nat.nth p k = 3 + 7 * (k / 3) + k % 3 := by
    intro k
    letI : Set.Infinite {x | p x} := hinf
    have hc : Nat.count p (3 + 7 * (k / 3) + k % 3) = k := hcount k
    have hpc : p (3 + 7 * (k / 3) + k % 3) := hpT k
    have hmain : Nat.nth p (Nat.count p (3 + 7 * (k / 3) + k % 3)) =
        3 + 7 * (k / 3) + k % 3 := by exact Nat.nth_count (hpT k)
    rw [hc] at hmain
    exact hmain
  have haexp : P7787183211420908185.a n = 3 + 7 * (n / 3) + n % 3 := by
    simp only [P7787183211420908185.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
    exact hntheq n
  rw [haexp]
  have hR : A047364 (n + 1) = A047364.P6091633767157942556.a n := by
    simp [A047364]
  rw [hR, hb n]
  push_cast <;> ring
