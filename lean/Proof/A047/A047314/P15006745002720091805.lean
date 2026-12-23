import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[7+a(n-2)]` with `a(0)=2, a(1)=3` -/
theorem A047314.P15006745002720091805.correct : A047314.P15006745002720091805.Spec := by
  classical
  have hf0 : P15006745002720091805.f1 0 = 2 :=
    SequenceMachineLib.rec_of_lt [2, 3] _ (by decide)
  have hf1 : P15006745002720091805.f1 1 = 3 :=
    SequenceMachineLib.rec_of_lt [2, 3] _ (by decide)
  have hfstep : ∀ n, 2 ≤ n → P15006745002720091805.f1 n =
      7 + P15006745002720091805.f1 (n - 2) := by
    intro n hn
    unfold P15006745002720091805.f1
    rw [SequenceMachineLib.rec_of_le _ _ (by simpa using hn)]
    simp only [show n - 2 < n by omega, ite_true]
  have hf_even : ∀ k, P15006745002720091805.f1 (2 * k) = 7 * k + 2 := by
    intro k
    induction k with
    | zero => simp [hf0]
    | succ k ih =>
      rw [hfstep (2 * (k + 1)) (by omega), show 2 * (k + 1) - 2 = 2 * k by omega, ih]
      ring
  have hf_odd : ∀ k, P15006745002720091805.f1 (2 * k + 1) = 7 * k + 3 := by
    intro k
    induction k with
    | zero => simp [hf1]
    | succ k ih =>
      rw [hfstep (2 * (k + 1) + 1) (by omega),
        show 2 * (k + 1) + 1 - 2 = 2 * k + 1 by omega, ih]
      ring
  have hP : ∀ x, (∀ j, P15006745002720091805.f1 j ≠ x) ↔ x % 7 ≠ 2 ∧ x % 7 ≠ 3 := by
    intro x
    constructor
    · intro hx
      constructor
      · intro hmod
        exact hx (2 * (x / 7)) (by rw [hf_even]; omega)
      · intro hmod
        exact hx (2 * (x / 7) + 1) (by rw [hf_odd]; omega)
    · rintro ⟨h2, h3⟩ j hj
      rcases Nat.even_or_odd j with ⟨k, hk⟩ | ⟨k, hk⟩
      · subst hk
        rw [show k + k = 2 * k by ring, hf_even] at hj
        exact h2 (by omega)
      · subst hk
        rw [hf_odd] at hj
        exact h3 (by omega)
  have hP0 : ∀ j, P15006745002720091805.f1 j ≠ 0 := (hP 0).mpr (by decide)
  have hP1 : ∀ j, P15006745002720091805.f1 j ≠ 1 := (hP 1).mpr (by decide)
  have hP2 : ¬ ∀ j, P15006745002720091805.f1 j ≠ 2 := by simp [hP]
  have hP3 : ¬ ∀ j, P15006745002720091805.f1 j ≠ 3 := by simp [hP]
  have hP4 : ∀ j, P15006745002720091805.f1 j ≠ 4 := (hP 4).mpr (by decide)
  have hP5 : ∀ j, P15006745002720091805.f1 j ≠ 5 := (hP 5).mpr (by decide)
  have hP6 : ∀ j, P15006745002720091805.f1 j ≠ 6 := (hP 6).mpr (by decide)
  have hcount_succ : ∀ n, Nat.count (fun x => ∀ j, P15006745002720091805.f1 j ≠ x) (n + 1) =
      Nat.count (fun x => ∀ j, P15006745002720091805.f1 j ≠ x) n +
        (if ∀ j, P15006745002720091805.f1 j ≠ n then 1 else 0) := by
    intro n
    exact Nat.count_succ _ n
  have hc0 : Nat.count (fun x => ∀ j, P15006745002720091805.f1 j ≠ x) 0 = 0 := by
    simp [Nat.count]
  have hc1 : Nat.count (fun x => ∀ j, P15006745002720091805.f1 j ≠ x) 1 = 1 := by
    rw [hcount_succ 0]
    simp [hc0, hP0]
  have hc2 : Nat.count (fun x => ∀ j, P15006745002720091805.f1 j ≠ x) 2 = 2 := by
    rw [hcount_succ 1]
    simp [hc1, hP1]
  have hc3 : Nat.count (fun x => ∀ j, P15006745002720091805.f1 j ≠ x) 3 = 2 := by
    rw [hcount_succ 2]
    simp [hc2, hP2]
  have hc4 : Nat.count (fun x => ∀ j, P15006745002720091805.f1 j ≠ x) 4 = 2 := by
    rw [hcount_succ 3]
    simp [hc3, hP3]
  have hc5 : Nat.count (fun x => ∀ j, P15006745002720091805.f1 j ≠ x) 5 = 3 := by
    rw [hcount_succ 4]
    simp [hc4, hP4]
  have hc6 : Nat.count (fun x => ∀ j, P15006745002720091805.f1 j ≠ x) 6 = 4 := by
    rw [hcount_succ 5]
    simp [hc5, hP5]
  have hc7 : Nat.count (fun x => ∀ j, P15006745002720091805.f1 j ≠ x) 7 = 5 := by
    rw [hcount_succ 6]
    simp [hc6, hP6]
  have hPadd : ∀ m, (∀ j, P15006745002720091805.f1 j ≠ m + 7) ↔
      (∀ j, P15006745002720091805.f1 j ≠ m) := by
    intro m
    rw [hP (m + 7), hP m]
    constructor
    · rintro ⟨h1, h2⟩
      constructor <;> omega
    · rintro ⟨h1, h2⟩
      constructor <;> omega
  have hcount7 : ∀ m, Nat.count (fun x => ∀ j, P15006745002720091805.f1 j ≠ x) (m + 7) =
      Nat.count (fun x => ∀ j, P15006745002720091805.f1 j ≠ x) m + 5 := by
    intro m
    induction m with
    | zero => simpa [hc0] using hc7
    | succ m ih =>
      have hInd : (if ∀ j, P15006745002720091805.f1 j ≠ m + 7 then 1 else 0) =
          (if ∀ j, P15006745002720091805.f1 j ≠ m then 1 else 0) := by
        by_cases hm : ∀ j, P15006745002720091805.f1 j ≠ m <;> simp [hPadd m, hm]
      rw [show m + 1 + 7 = (m + 7) + 1 by omega, hcount_succ (m + 7), hcount_succ m, hInd, ih]
      omega
  have hinf : (Set.ofPred (fun x => ∀ j, P15006745002720091805.f1 j ≠ x)).Infinite := by
    have hinj : Function.Injective (fun k : ℕ => 7 * k) := by
      intro x y h
      change 7 * x = 7 * y at h
      omega
    have hsub : Set.range (fun k : ℕ => 7 * k) ⊆
        Set.ofPred (fun x => ∀ j, P15006745002720091805.f1 j ≠ x) := by
      rintro _ ⟨k, rfl⟩
      change ∀ j, P15006745002720091805.f1 j ≠ 7 * k
      rw [hP]
      constructor <;> omega
    exact (Set.infinite_range_of_injective hinj).mono hsub
  have ha_eq : ∀ n, P15006745002720091805.a n =
      Nat.nth (fun x => ∀ j, P15006745002720091805.f1 j ≠ x) n := by
    intro n
    simp [P15006745002720091805.a, SequenceMachineLib.nth_eq]
  have hcount_a : ∀ n, Nat.count (fun x => ∀ j, P15006745002720091805.f1 j ≠ x)
      (P15006745002720091805.a n) = n := by
    intro n
    rw [ha_eq]
    exact Nat.count_nth_of_infinite hinf n
  have hmem_a : ∀ n, ∀ j, P15006745002720091805.f1 j ≠ P15006745002720091805.a n := by
    intro n
    rw [ha_eq]
    exact Nat.nth_mem_of_infinite hinf n
  have hnth_of : ∀ x, (∀ j, P15006745002720091805.f1 j ≠ x) →
      Nat.nth (fun x => ∀ j, P15006745002720091805.f1 j ≠ x)
        (Nat.count (fun x => ∀ j, P15006745002720091805.f1 j ≠ x) x) = x := by
    intro x hx
    exact Nat.nth_count hx
  have ha0 : P15006745002720091805.a 0 = 0 := by
    have h := hnth_of 0 hP0
    rw [hc0] at h
    rw [ha_eq 0]
    exact h
  have ha1 : P15006745002720091805.a 1 = 1 := by
    have h := hnth_of 1 hP1
    rw [hc1] at h
    rw [ha_eq 1]
    exact h
  have ha2 : P15006745002720091805.a 2 = 4 := by
    have h := hnth_of 4 hP4
    rw [hc4] at h
    rw [ha_eq 2]
    exact h
  have ha3 : P15006745002720091805.a 3 = 5 := by
    have h := hnth_of 5 hP5
    rw [hc5] at h
    rw [ha_eq 3]
    exact h
  have ha4 : P15006745002720091805.a 4 = 6 := by
    have h := hnth_of 6 hP6
    rw [hc6] at h
    rw [ha_eq 4]
    exact h
  have ha5 : P15006745002720091805.a 5 = 7 := by
    have hP7 : ∀ j, P15006745002720091805.f1 j ≠ 7 := (hP 7).mpr (by decide)
    have h := hnth_of 7 hP7
    rw [hc7] at h
    rw [ha_eq 5]
    exact h
  have ha_shift : ∀ n, P15006745002720091805.a (n + 5) = P15006745002720091805.a n + 7 := by
    intro n
    have hPcand : ∀ j, P15006745002720091805.f1 j ≠ P15006745002720091805.a n + 7 :=
      (hPadd (P15006745002720091805.a n)).mpr (hmem_a n)
    have hnth := hnth_of (P15006745002720091805.a n + 7) hPcand
    rw [hcount7 (P15006745002720091805.a n), hcount_a n] at hnth
    rw [ha_eq (n + 5)]
    exact hnth
  have hB : ∀ n, A047314.P876396491960630630.a n =
      SequenceMachineLib.ogf [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] n := by
    intro n
    simp [A047314.P876396491960630630.a]
  have hRHS : ∀ n, A047314 (n + 1) =
      SequenceMachineLib.ogf [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] n := by
    intro n
    simp [A047314, hB]
  have hog0 : SequenceMachineLib.ogf [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 0 = 0 := by
    simp [SequenceMachineLib.ogf_zero, List.getD]
  have hog1 : SequenceMachineLib.ogf [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 1 = 1 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, List.getD, hog0] <;> norm_num [List.getD]
  have hog2 : SequenceMachineLib.ogf [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 2 = 4 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, List.getD, hog0, hog1] <;> norm_num [List.getD]
  have hog3 : SequenceMachineLib.ogf [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 3 = 5 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, List.getD, hog0, hog1, hog2] <;> norm_num [List.getD]
  have hog4 : SequenceMachineLib.ogf [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 4 = 6 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, List.getD, hog0, hog1, hog2, hog3] <;> norm_num [List.getD]
  have hog5 : SequenceMachineLib.ogf [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] 5 = 7 := by
    rw [SequenceMachineLib.ogf_apply]
    simp [Finset.sum_range_succ, List.getD, hog0, hog1, hog2, hog3, hog4] <;> norm_num [List.getD]
  have hrec : ∀ n, 6 ≤ n →
      SequenceMachineLib.ogf [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] n =
      SequenceMachineLib.ogf [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] (n - 1) +
      SequenceMachineLib.ogf [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] (n - 5) -
      SequenceMachineLib.ogf [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] (n - 6) := by
    intro n hn
    have h := SequenceMachineLib.ogf_eq_lags [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] n
      (show (6 : ℕ) ≤ n by omega) (show (7 : ℕ) ≤ n + 1 by omega)
    rw [h]
    simp [Finset.sum_range_succ, List.getD] <;> ring
  have key : ∀ n, (P15006745002720091805.a n : ℤ) =
      SequenceMachineLib.ogf [0, 1, 3, 1, 1, 1] [1, -1, 0, 0, 0, -1, 1] n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn6 : n < 6
      · interval_cases n <;>
          simp [ha0, ha1, ha2, ha3, ha4, ha5, hog0, hog1, hog2, hog3, hog4, hog5]
      · have hn6' : 6 ≤ n := by omega
        have s1 : P15006745002720091805.a (n - 1) = P15006745002720091805.a (n - 6) + 7 := by
          have h := ha_shift (n - 6)
          rwa [show (n - 6) + 5 = n - 1 by omega] at h
        have s2 : P15006745002720091805.a n = P15006745002720091805.a (n - 5) + 7 := by
          have h := ha_shift (n - 5)
          rwa [show (n - 5) + 5 = n by omega] at h
        have ih1 := ih (n - 1) (by omega)
        have ih5 := ih (n - 5) (by omega)
        have ih6 := ih (n - 6) (by omega)
        rw [hrec n hn6', ← ih1, ← ih5, ← ih6, s2, s1]
        push_cast
        ring
  intro n
  rw [hRHS n]
  exact key n
