import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[4/gcd(4, n%3)]-1` -/
theorem A047289.P12466162394716571571.correct : A047289.P12466162394716571571.Spec := by
  intro n
  have hA : ∀ m : ℕ, (A047289 (m + 1) : ℚ) =
      (A047289.P5125561655512386469.a m : ℚ) := by
    intro m
    simp [A047289]
  have hb0 : A047289.P5125561655512386469.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 4, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
      (show (0 : ℕ) < ([0, 4, 6, 7] : List ℤ).length by decide)
    simpa [A047289.P5125561655512386469.a] using h
  have hb1 : A047289.P5125561655512386469.a 1 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 4, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
      (show (1 : ℕ) < ([0, 4, 6, 7] : List ℤ).length by decide)
    simpa [A047289.P5125561655512386469.a] using h
  have hb2 : A047289.P5125561655512386469.a 2 = 6 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 4, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
      (show (2 : ℕ) < ([0, 4, 6, 7] : List ℤ).length by decide)
    simpa [A047289.P5125561655512386469.a] using h
  have hb3 : A047289.P5125561655512386469.a 3 = 7 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 4, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
      (show (3 : ℕ) < ([0, 4, 6, 7] : List ℤ).length by decide)
    simpa [A047289.P5125561655512386469.a] using h
  have hb_step : ∀ n : ℕ, 4 ≤ n →
      A047289.P5125561655512386469.a n =
        A047289.P5125561655512386469.a (n - 1) +
          A047289.P5125561655512386469.a (n - 3) -
            A047289.P5125561655512386469.a (n - 4) := by
    intro n hn
    have hlen : ([0, 4, 6, 7] : List ℤ).length ≤ n := by simpa using hn
    have h := SequenceMachineLib.rec_of_le ([0, 4, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) hlen
    have e1 : n - 1 < n := by omega
    have e3 : n - 3 < n := by omega
    have e4 : n - 4 < n := by omega
    simpa [A047289.P5125561655512386469.a, e1, e3, e4] using h
  have hf3 : ∀ j : ℕ, A047289.P12466162394716571571.f1 (j + 3) =
      A047289.P12466162394716571571.f1 j := by
    intro j
    have hm : (j + 3) % 3 = j % 3 := by omega
    simp only [A047289.P12466162394716571571.f1, SequenceMachineLib.memo_apply, hm]
  have hsum_step : ∀ n : ℕ, 1 ≤ n →
      A047289.P12466162394716571571.a n =
        A047289.P12466162394716571571.a (n - 1) +
          A047289.P12466162394716571571.f1 n := by
    intro n hn
    have e : n - 1 + 1 = n := by omega
    simp only [A047289.P12466162394716571571.a, SequenceMachineLib.memo_apply]
    rw [e, Finset.sum_range_succ]
    ring
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [hA n]
    by_cases hn4 : n < 4
    · interval_cases n <;>
        norm_num [A047289.P12466162394716571571.a,
          A047289.P12466162394716571571.f1, Finset.sum_range_succ, hb0, hb1, hb2, hb3]
    · have hn : 4 ≤ n := by omega
      have ih1 : A047289.P12466162394716571571.a (n - 1) =
          (A047289.P5125561655512386469.a (n - 1) : ℚ) := by
        have h := ih (n - 1) (by omega)
        rwa [hA (n - 1)] at h
      have ih3 : A047289.P12466162394716571571.a (n - 3) =
          (A047289.P5125561655512386469.a (n - 3) : ℚ) := by
        have h := ih (n - 3) (by omega)
        rwa [hA (n - 3)] at h
      have ih4 : A047289.P12466162394716571571.a (n - 4) =
          (A047289.P5125561655512386469.a (n - 4) : ℚ) := by
        have h := ih (n - 4) (by omega)
        rwa [hA (n - 4)] at h
      have hf_eq : A047289.P12466162394716571571.f1 n =
          A047289.P12466162394716571571.f1 (n - 3) := by
        have h := hf3 (n - 3)
        have e : n - 3 + 3 = n := by omega
        rw [e] at h
        exact h
      have hdiff : A047289.P12466162394716571571.f1 (n - 3) =
          A047289.P12466162394716571571.a (n - 3) -
            A047289.P12466162394716571571.a (n - 4) := by
        have h := hsum_step (n - 3) (by omega)
        have e : n - 3 - 1 = n - 4 := by omega
        rw [e] at h
        rw [h]
        ring
      calc A047289.P12466162394716571571.a n =
            A047289.P12466162394716571571.a (n - 1) +
              A047289.P12466162394716571571.f1 (n - 3) := by
            rw [hsum_step n (by omega), hf_eq]
        _ = (A047289.P5125561655512386469.a (n - 1) : ℚ) +
              ((A047289.P5125561655512386469.a (n - 3) : ℚ) -
                (A047289.P5125561655512386469.a (n - 4) : ℚ)) := by
            rw [ih1, hdiff, ih3, ih4]
        _ = (A047289.P5125561655512386469.a n : ℚ) := by
            rw [hb_step n hn]; push_cast; ring
