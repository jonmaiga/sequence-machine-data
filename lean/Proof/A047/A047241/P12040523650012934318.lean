import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `and(3*n, -2)+1` -/
theorem A047241.P12040523650012934318.correct : A047241.P12040523650012934318.Spec := by
  intro n
  have hland : ∀ m : ℕ, Int.land (m : ℤ) (-2) = ((m.ldiff 1 : ℕ) : ℤ) := fun m => rfl
  have hbit_false : ∀ q : ℕ, Nat.bit false q = 2 * q := fun q => rfl
  have hbit_true : ∀ q : ℕ, Nat.bit true q = 2 * q + 1 := fun q => rfl
  have htest1_zero : Nat.testBit 1 0 = true := by decide
  have htest1_succ : ∀ i : ℕ, Nat.testBit 1 (i + 1) = false := by
    intro i
    rw [Nat.testBit_succ]
    simp
  have hb0 : ∀ q : ℕ, Nat.testBit (Nat.bit false q) 0 = false := by
    intro q
    have hm : (2 * q) % 2 = 0 := by omega
    rw [Nat.testBit_zero, hbit_false q, hm]
    decide
  have hldiff_even : ∀ q : ℕ, (Nat.bit false q).ldiff 1 = Nat.bit false q := by
    intro q
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_ldiff]
    cases i with
    | zero => simp only [hb0 q, htest1_zero, Bool.not_true, Bool.and_false]
    | succ i => simp only [htest1_succ i, Bool.not_false, Bool.and_true]
  have hldiff_odd : ∀ q : ℕ, (Nat.bit true q).ldiff 1 = Nat.bit false q := by
    intro q
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_ldiff]
    cases i with
    | zero => simp only [htest1_zero, Bool.not_true, Bool.and_false, hb0 q]
    | succ i =>
      have d1 : (Nat.bit true q) / 2 = q := by
        have h := hbit_true q
        omega
      have d2 : (Nat.bit false q) / 2 = q := by
        have h := hbit_false q
        omega
      simp only [htest1_succ i, Bool.not_false, Bool.and_true, Nat.testBit_succ, d1, d2]
  have hb : ∀ k : ℕ, Int.land (3 * (k : ℤ)) (-2) + 1 =
      if Even k then 3 * (k : ℤ) + 1 else 3 * (k : ℤ) := by
    intro k
    rw [show (3 * (k : ℤ)) = ((3 * k : ℕ) : ℤ) by simp, hland]
    rcases Nat.even_or_odd k with he | ho
    · have he' := he
      obtain ⟨q, hq⟩ := he
      have h3 : 3 * k = Nat.bit false (3 * q) := by
        rw [hbit_false]
        omega
      rw [if_pos he', h3, hldiff_even, hbit_false]
    · obtain ⟨q, hq⟩ := ho
      have h3 : 3 * k = Nat.bit true (3 * q + 1) := by
        rw [hbit_true]
        omega
      have hne : ¬ Even k := by
        rintro ⟨r, hr⟩
        omega
      rw [if_neg hne, h3, hldiff_odd, hbit_false]
      omega
  have hrec0 : A047241.P5476610723129142598.a 0 = 1 := by
    show SequenceMachineLib.rec [1] (fun n a => (6 * (n + 1) : ℤ) - a (n - 1) - 8) 0 = 1
    have h := SequenceMachineLib.rec_of_lt [1]
      (fun n a => (6 * (n + 1) : ℤ) - a (n - 1) - 8) (n := 0) (by decide)
    simpa using h
  have hrec : ∀ k : ℕ, A047241.P5476610723129142598.a (k + 1) =
      6 * (((k + 1 : ℕ) : ℤ) + 1) - A047241.P5476610723129142598.a k - 8 := by
    intro k
    show SequenceMachineLib.rec [1] (fun n a => (6 * (n + 1) : ℤ) - a (n - 1) - 8) (k + 1) =
      6 * (((k + 1 : ℕ) : ℤ) + 1) -
        SequenceMachineLib.rec [1] (fun n a => (6 * (n + 1) : ℤ) - a (n - 1) - 8) k - 8
    have h := SequenceMachineLib.rec_of_le [1]
      (fun n a => (6 * (n + 1) : ℤ) - a (n - 1) - 8) (n := k + 1)
      (by show (1 : ℕ) ≤ k + 1; omega)
    rw [h]
    have hlt : k < k + 1 := by omega
    simp [hlt] <;> ring
  induction n with
  | zero =>
    show Int.land (3 * ((0 : ℕ) : ℤ)) (-2) + 1 =
      A047241.P5476610723129142598.a 0
    rw [hb 0, hrec0]
    simp
  | succ n ih =>
    have ih' : Int.land (3 * (n : ℤ)) (-2) + 1 =
        A047241.P5476610723129142598.a n := ih
    show Int.land (3 * (((n + 1 : ℕ)) : ℤ)) (-2) + 1 =
      A047241.P5476610723129142598.a (n + 1)
    rw [hb (n + 1), hrec n]
    rw [hb n] at ih'
    rcases Nat.even_or_odd n with he | ho
    · have hne : ¬ Even (n + 1) := by
        rintro ⟨r, hr⟩
        obtain ⟨q, hq⟩ := he
        omega
      rw [if_pos he] at ih'
      rw [if_neg hne]
      omega
    · have hne : ¬ Even n := by
        rintro ⟨r, hr⟩
        obtain ⟨q, hq⟩ := ho
        omega
      have hev : Even (n + 1) := by
        obtain ⟨q, hq⟩ := ho
        exact ⟨q + 1, by omega⟩
      rw [if_neg hne] at ih'
      rw [if_pos hev]
      omega
