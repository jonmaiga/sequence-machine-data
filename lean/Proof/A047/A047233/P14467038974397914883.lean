import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `fp[or(1, n)]+2*n` -/
theorem A047233.P14467038974397914883.correct : A047233.P14467038974397914883.Spec := by
  intro n
  have hB0 : A047233.P16963656262737619274.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0] : List ℤ)
      (fun n a => (6 * (n + 1) : ℤ) - a (n - 1) - 8) (n := 0) (by simp)
    simpa [A047233.P16963656262737619274.a] using h
  have hBstep : ∀ n : ℕ, 0 < n →
      A047233.P16963656262737619274.a n =
        (6 * (n + 1) : ℤ) - A047233.P16963656262737619274.a (n - 1) - 8 := by
    intro m hm
    have hlen : ([0] : List ℤ).length ≤ m := by
      show 1 ≤ m
      omega
    have h := SequenceMachineLib.rec_of_le ([0] : List ℤ)
      (fun n a => (6 * (n + 1) : ℤ) - a (n - 1) - 8) (n := m) hlen
    simpa [A047233.P16963656262737619274.a, show m - 1 < m by omega] using h
  have hBpair : ∀ k : ℕ,
      A047233.P16963656262737619274.a (2 * k) = 6 * (k : ℤ) ∧
      A047233.P16963656262737619274.a (2 * k + 1) = 6 * (k : ℤ) + 4 := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, ?_⟩
      · simpa using hB0
      · have h1 : A047233.P16963656262737619274.a 1 = 4 := by
          rw [hBstep 1 (by norm_num)]
          norm_num [hB0]
        simpa using h1
    | succ k ih =>
      obtain ⟨ih1, ih2⟩ := ih
      have he : A047233.P16963656262737619274.a (2 * (k + 1)) =
          6 * ((k + 1 : ℕ) : ℤ) := by
        rw [hBstep (2 * (k + 1)) (by omega),
          show 2 * (k + 1) - 1 = 2 * k + 1 by omega, ih2]
        push_cast
        ring
      have ho : A047233.P16963656262737619274.a (2 * (k + 1) + 1) =
          6 * ((k + 1 : ℕ) : ℤ) + 4 := by
        rw [hBstep (2 * (k + 1) + 1) (by omega),
          show 2 * (k + 1) + 1 - 1 = 2 * (k + 1) by omega, he]
        push_cast
        ring
      exact ⟨he, ho⟩
  have ha : ∀ m : ℕ, A047233.P14467038974397914883.a m =
      Nat.nth (fun j => m < Nat.lor 1 j) 0 + 2 * m := by
    intro m
    rfl
  have key : ∀ (p : ℕ → Prop) [DecidablePred p] (J : ℕ),
      p J → (∀ j, j < J → ¬ p j) → Nat.nth p 0 = J := by
    intro p _ J hp hmin
    have hc : Nat.count p J = 0 := by
      simp [Nat.count]
      exact hmin
    have h := Nat.nth_count hp
    rwa [hc] at h
  have hlor : ∀ j : ℕ, Nat.lor 1 j = 2 * (j / 2) + 1 := by
    intro j
    apply Nat.eq_of_testBit_eq
    intro i
    change ((1 : ℕ) ||| j).testBit i = (2 * (j / 2) + 1).testBit i
    rw [Nat.testBit_lor]
    cases i with
    | zero =>
        have hmod : (2 * (j / 2) + 1) % 2 = 1 := by omega
        simp [Nat.testBit_zero, Nat.odd_iff, hmod]
    | succ i =>
        simp only [Nat.testBit_succ]
        have hdiv : (2 * (j / 2) + 1) / 2 = j / 2 := by omega
        rw [hdiv]
        simp
  have hlor_prop : ∀ j : ℕ,
      j ≤ Nat.lor 1 j ∧ Nat.lor 1 j ≤ j + 1 ∧ (Nat.lor 1 j) % 2 = 1 := by
    intro j
    have h := hlor j
    refine ⟨by omega, by omega, by omega⟩
  have hnth_even : ∀ k : ℕ, Nat.nth (fun j => 2 * k < Nat.lor 1 j) 0 = 2 * k := by
    intro k
    apply key
    · have h := hlor_prop (2 * k)
      omega
    · intro j hj hlt
      have h := hlor_prop j
      omega
  have hnth_odd : ∀ k : ℕ,
      Nat.nth (fun j => 2 * k + 1 < Nat.lor 1 j) 0 = 2 * k + 2 := by
    intro k
    apply key
    · have h := hlor_prop (2 * k + 2)
      omega
    · intro j hj hlt
      have h := hlor_prop j
      omega
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [ha, show k + k = 2 * k by ring, hnth_even k]
    show ((2 * k + 2 * (2 * k) : ℕ) : ℤ) =
      A047233.P16963656262737619274.a (2 * k)
    rw [(hBpair k).1]
    push_cast
    ring
  · rw [ha, hnth_odd k]
    show ((2 * k + 2 + 2 * (2 * k + 1) : ℕ) : ℤ) =
      A047233.P16963656262737619274.a (2 * k + 1)
    rw [(hBpair k).2]
    push_cast
    ring
