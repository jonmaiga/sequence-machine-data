import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[A047289(n+1)-1]` -/
theorem A047351.P18245038478014097494.correct : A047351.P18245038478014097494.Spec := by
  classical
  have hBlt : ∀ j (hj : j < ([0, 4, 6, 7] : List ℤ).length),
      A047289.P5125561655512386469.a j = ([0, 4, 6, 7] : List ℤ)[j]'hj :=
    fun j hj => SequenceMachineLib.rec_of_lt ([0, 4, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) hj
  have hClt : ∀ j (hj : j < ([0, 1, 2, 4, 7] : List ℤ).length),
      A047351.P4089173670636868111.a j = ([0, 1, 2, 4, 7] : List ℤ)[j]'hj :=
    fun j hj => SequenceMachineLib.rec_of_lt ([0, 1, 2, 4, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) hj
  have hB0 : A047289.P5125561655512386469.a 0 = 0 := by
    rw [hBlt 0 (by decide)]; decide
  have hB1 : A047289.P5125561655512386469.a 1 = 4 := by
    rw [hBlt 1 (by decide)]; decide
  have hB2 : A047289.P5125561655512386469.a 2 = 6 := by
    rw [hBlt 2 (by decide)]; decide
  have hB3 : A047289.P5125561655512386469.a 3 = 7 := by
    rw [hBlt 3 (by decide)]; decide
  have hC0 : A047351.P4089173670636868111.a 0 = 0 := by
    rw [hClt 0 (by decide)]; decide
  have hC1 : A047351.P4089173670636868111.a 1 = 1 := by
    rw [hClt 1 (by decide)]; decide
  have hC2 : A047351.P4089173670636868111.a 2 = 2 := by
    rw [hClt 2 (by decide)]; decide
  have hC3 : A047351.P4089173670636868111.a 3 = 4 := by
    rw [hClt 3 (by decide)]; decide
  have hC4 : A047351.P4089173670636868111.a 4 = 7 := by
    rw [hClt 4 (by decide)]; decide
  have hBrec : ∀ j, 4 ≤ j →
      A047289.P5125561655512386469.a j =
        A047289.P5125561655512386469.a (j - 1) +
          A047289.P5125561655512386469.a (j - 3) -
          A047289.P5125561655512386469.a (j - 4) := by
    intro j hj
    have h := SequenceMachineLib.rec_of_le ([0, 4, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := j) hj
    simp only [] at h
    rw [if_pos (show j - 1 < j by omega), if_pos (show j - 3 < j by omega),
      if_pos (show j - 4 < j by omega)] at h
    exact h
  have hCrec : ∀ j, 5 ≤ j →
      A047351.P4089173670636868111.a j =
        A047351.P4089173670636868111.a (j - 1) +
          A047351.P4089173670636868111.a (j - 4) -
          A047351.P4089173670636868111.a (j - 5) := by
    intro j hj
    have h := SequenceMachineLib.rec_of_le ([0, 1, 2, 4, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := j) hj
    simp only [] at h
    rw [if_pos (show j - 1 < j by omega), if_pos (show j - 4 < j by omega),
      if_pos (show j - 5 < j by omega)] at h
    exact h
  have hBshift : ∀ k, A047289.P5125561655512386469.a (k + 3) =
      A047289.P5125561655512386469.a k + 7 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k = 0
      · subst hk
        simp [hB3, hB0]
      · have hrec := hBrec (k + 3) (by omega)
        rw [show k + 3 - 1 = k + 2 by omega, show k + 3 - 3 = k by omega,
          show k + 3 - 4 = k - 1 by omega] at hrec
        have hih := ih (k - 1) (by omega)
        rw [show k - 1 + 3 = k + 2 by omega] at hih
        rw [hrec, hih]
        ring
  have hCshift : ∀ k, A047351.P4089173670636868111.a (k + 4) =
      A047351.P4089173670636868111.a k + 7 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k = 0
      · subst hk
        simp [hC4, hC0]
      · have hrec := hCrec (k + 4) (by omega)
        rw [show k + 4 - 1 = k + 3 by omega, show k + 4 - 4 = k by omega,
          show k + 4 - 5 = k - 1 by omega] at hrec
        have hih := ih (k - 1) (by omega)
        rw [show k - 1 + 4 = k + 3 by omega] at hih
        rw [hrec, hih]
        ring
  have hBval : ∀ q : ℕ,
      A047289.P5125561655512386469.a (3 * q) = 7 * (q : ℤ) ∧
      A047289.P5125561655512386469.a (3 * q + 1) = 7 * (q : ℤ) + 4 ∧
      A047289.P5125561655512386469.a (3 * q + 2) = 7 * (q : ℤ) + 6 := by
    intro q
    induction q with
    | zero =>
      refine ⟨?_, ?_, ?_⟩ <;> simp [hB0, hB1, hB2]
    | succ q ih =>
      obtain ⟨ih0, ih1, ih2⟩ := ih
      refine ⟨?_, ?_, ?_⟩
      · rw [show 3 * (q + 1) = (3 * q) + 3 by ring, hBshift (3 * q), ih0]
        push_cast; ring
      · rw [show 3 * (q + 1) + 1 = (3 * q + 1) + 3 by ring, hBshift (3 * q + 1), ih1]
        push_cast; ring
      · rw [show 3 * (q + 1) + 2 = (3 * q + 2) + 3 by ring, hBshift (3 * q + 2), ih2]
        push_cast; ring
  have hCval : ∀ q : ℕ,
      A047351.P4089173670636868111.a (4 * q) = 7 * (q : ℤ) ∧
      A047351.P4089173670636868111.a (4 * q + 1) = 7 * (q : ℤ) + 1 ∧
      A047351.P4089173670636868111.a (4 * q + 2) = 7 * (q : ℤ) + 2 ∧
      A047351.P4089173670636868111.a (4 * q + 3) = 7 * (q : ℤ) + 4 := by
    intro q
    induction q with
    | zero =>
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [hC0, hC1, hC2, hC3]
    | succ q ih =>
      obtain ⟨ih0, ih1, ih2, ih3⟩ := ih
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [show 4 * (q + 1) = (4 * q) + 4 by ring, hCshift (4 * q), ih0]
        push_cast; ring
      · rw [show 4 * (q + 1) + 1 = (4 * q + 1) + 4 by ring, hCshift (4 * q + 1), ih1]
        push_cast; ring
      · rw [show 4 * (q + 1) + 2 = (4 * q + 2) + 4 by ring, hCshift (4 * q + 2), ih2]
        push_cast; ring
      · rw [show 4 * (q + 1) + 3 = (4 * q + 3) + 4 by ring, hCshift (4 * q + 3), ih3]
        push_cast; ring
  have hf1 : ∀ j, P18245038478014097494.f1 j =
      A047289.P5125561655512386469.a j - 1 := by
    intro j
    rfl
  have hfmod : ∀ j,
      P18245038478014097494.f1 j = 7 * ((j / 3 : ℕ) : ℤ) - 1 ∨
      P18245038478014097494.f1 j = 7 * ((j / 3 : ℕ) : ℤ) + 3 ∨
      P18245038478014097494.f1 j = 7 * ((j / 3 : ℕ) : ℤ) + 5 := by
    intro j
    have hr : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
    rcases hr with hr | hr | hr
    · left
      have hBj : A047289.P5125561655512386469.a j =
          7 * ((j / 3 : ℕ) : ℤ) := by
        have h := (hBval (j / 3)).1
        rw [show 3 * (j / 3) = j by omega] at h
        exact h
      rw [hf1 j, hBj]
    · right; left
      have hBj : A047289.P5125561655512386469.a j =
          7 * ((j / 3 : ℕ) : ℤ) + 4 := by
        have h := (hBval (j / 3)).2.1
        rw [show 3 * (j / 3) + 1 = j by omega] at h
        exact h
      rw [hf1 j, hBj]; ring
    · right; right
      have hBj : A047289.P5125561655512386469.a j =
          7 * ((j / 3 : ℕ) : ℤ) + 6 := by
        have h := (hBval (j / 3)).2.2
        rw [show 3 * (j / 3) + 2 = j by omega] at h
        exact h
      rw [hf1 j, hBj]; ring
  have hall : ∀ x : ℕ, (∀ j, P18245038478014097494.f1 j ≠ (x : ℤ)) ↔
      x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 4 := by
    intro x
    constructor
    · intro hx
      have h1 := hx (3 * (x / 7) + 1)
      have h2 := hx (3 * (x / 7) + 2)
      have h3 := hx (3 * (x / 7) + 3)
      have hB3q : A047289.P5125561655512386469.a (3 * (x / 7) + 3) =
          7 * ((x / 7 : ℕ) : ℤ) + 7 := by
        rw [hBshift (3 * (x / 7)), (hBval (x / 7)).1]
      rw [hf1 (3 * (x / 7) + 1), (hBval (x / 7)).2.1] at h1
      rw [hf1 (3 * (x / 7) + 2), (hBval (x / 7)).2.2] at h2
      rw [hf1 (3 * (x / 7) + 3), hB3q] at h3
      omega
    · intro hx j hj
      rcases hfmod j with h | h | h <;> rw [h] at hj <;> omega
  have hcount : ∀ m : ℕ,
      Nat.count (fun x : ℕ => ∀ j, P18245038478014097494.f1 j ≠ (x : ℤ)) m =
        4 * (m / 7) + min (m % 7) 3 + (if 5 ≤ m % 7 then 1 else 0) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      by_cases hm1 : ∀ j, P18245038478014097494.f1 j ≠ (m : ℤ)
      · rw [if_pos hm1]
        have hmod := (hall m).mp hm1
        split_ifs <;> omega
      · rw [if_neg hm1]
        have hmod : ¬ (m % 7 = 0 ∨ m % 7 = 1 ∨ m % 7 = 2 ∨ m % 7 = 4) :=
          fun h => hm1 ((hall m).mpr h)
        split_ifs <;> omega
  intro n
  have hfinal : ∀ m : ℕ, (∀ j, P18245038478014097494.f1 j ≠ (m : ℤ)) →
      Nat.count (fun x : ℕ => ∀ j, P18245038478014097494.f1 j ≠ (x : ℤ)) m = n →
      (m : ℤ) = A047351.P4089173670636868111.a n →
      ((P18245038478014097494.a n : ℕ) : ℤ) = A047351 (n + 1) := by
    intro m hpm hcountm hmix
    have hnth0 := Nat.nth_count
      (p := fun x : ℕ => ∀ j, P18245038478014097494.f1 j ≠ (x : ℤ)) hpm
    rw [hcountm] at hnth0
    have ha : P18245038478014097494.a n = m := by
      simp only [P18245038478014097494.a, SequenceMachineLib.memo_apply,
        SequenceMachineLib.nth_eq]
      exact hnth0
    rw [ha]
    exact hmix
  have hnmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hnmod with hr | hr | hr | hr
  · apply hfinal (m := 7 * (n / 4))
    · exact (hall _).mpr (by omega)
    · rw [hcount]; split_ifs <;> omega
    · have hCn : A047351.P4089173670636868111.a n =
          7 * ((n / 4 : ℕ) : ℤ) := by
        have h := (hCval (n / 4)).1
        rw [show 4 * (n / 4) = n by omega] at h
        exact h
      rw [hCn]; push_cast; ring
  · apply hfinal (m := 7 * (n / 4) + 1)
    · exact (hall _).mpr (by omega)
    · rw [hcount]; split_ifs <;> omega
    · have hCn : A047351.P4089173670636868111.a n =
          7 * ((n / 4 : ℕ) : ℤ) + 1 := by
        have h := (hCval (n / 4)).2.1
        rw [show 4 * (n / 4) + 1 = n by omega] at h
        exact h
      rw [hCn]; push_cast; ring
  · apply hfinal (m := 7 * (n / 4) + 2)
    · exact (hall _).mpr (by omega)
    · rw [hcount]; split_ifs <;> omega
    · have hCn : A047351.P4089173670636868111.a n =
          7 * ((n / 4 : ℕ) : ℤ) + 2 := by
        have h := (hCval (n / 4)).2.2.1
        rw [show 4 * (n / 4) + 2 = n by omega] at h
        exact h
      rw [hCn]; push_cast; ring
  · apply hfinal (m := 7 * (n / 4) + 4)
    · exact (hall _).mpr (by omega)
    · rw [hcount]; split_ifs <;> omega
    · have hCn : A047351.P4089173670636868111.a n =
          7 * ((n / 4 : ℕ) : ℤ) + 4 := by
        have h := (hCval (n / 4)).2.2.2
        rw [show 4 * (n / 4) + 3 = n by omega] at h
        exact h
      rw [hCn]; push_cast; ring
