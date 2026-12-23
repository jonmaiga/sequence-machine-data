import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `floor(∑[n%4/2]+n)` -/
theorem A047283.P6698562221894278112.correct : A047283.P6698562221894278112.Spec := by
  intro n
  have hsum : ∀ k : ℕ, ∑ j ∈ Finset.range (k + 1), (((j % 4 : ℕ) : ℚ) / 2) =
      3 * ((k / 4 : ℕ) : ℚ) + ((k % 4 : ℕ) : ℚ) * (((k % 4 : ℕ) : ℚ) + 1) / 4 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hlt : k % 4 < 4 := Nat.mod_lt k (show 0 < 4 by norm_num)
      have hcase : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
      rw [Finset.sum_range_succ, ih]
      rcases hcase with hk | hk | hk | hk
      · have hmod : (k + 1) % 4 = 1 := by omega
        have hdiv : (k + 1) / 4 = k / 4 := by omega
        rw [hk, hmod, hdiv]
        push_cast
        ring
      · have hmod : (k + 1) % 4 = 2 := by omega
        have hdiv : (k + 1) / 4 = k / 4 := by omega
        rw [hk, hmod, hdiv]
        push_cast
        ring
      · have hmod : (k + 1) % 4 = 3 := by omega
        have hdiv : (k + 1) / 4 = k / 4 := by omega
        rw [hk, hmod, hdiv]
        push_cast
        ring
      · have hmod : (k + 1) % 4 = 0 := by omega
        have hdiv : (k + 1) / 4 = k / 4 + 1 := by omega
        rw [hk, hmod, hdiv]
        push_cast
        ring
  have hL : ∀ k : ℕ, A047283.P6698562221894278112.a k =
      7 * ((k / 4 : ℕ) : ℤ) + ((k % 4 : ℕ) : ℤ) * (((k % 4 : ℕ) : ℤ) + 1) / 2 := by
    intro k
    have hkdecomp : (k : ℚ) = 4 * ((k / 4 : ℕ) : ℚ) + ((k % 4 : ℕ) : ℚ) := by
      have h := Nat.div_add_mod k 4
      exact_mod_cast h.symm
    have hlt : k % 4 < 4 := Nat.mod_lt k (show 0 < 4 by norm_num)
    have hcase : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    simp only [A047283.P6698562221894278112.a,
      A047283.P6698562221894278112.f1, SequenceMachineLib.memo_apply]
    rw [hsum k, hkdecomp]
    rcases hcase with hk | hk | hk | hk
    · have hR : 7 * ((k / 4 : ℕ) : ℤ) + ((k % 4 : ℕ) : ℤ) * (((k % 4 : ℕ) : ℤ) + 1) / 2 =
          7 * ((k / 4 : ℕ) : ℤ) + 0 := by
        rw [hk]
        norm_num
      rw [hR, hk]
      refine Int.floor_eq_iff.mpr ⟨?_, ?_⟩ <;>
        simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat,
          Int.cast_zero, Int.cast_one] <;> linarith
    · have hR : 7 * ((k / 4 : ℕ) : ℤ) + ((k % 4 : ℕ) : ℤ) * (((k % 4 : ℕ) : ℤ) + 1) / 2 =
          7 * ((k / 4 : ℕ) : ℤ) + 1 := by
        rw [hk]
        norm_num
      rw [hR, hk]
      refine Int.floor_eq_iff.mpr ⟨?_, ?_⟩ <;>
        simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat,
          Int.cast_zero, Int.cast_one] <;> linarith
    · have hR : 7 * ((k / 4 : ℕ) : ℤ) + ((k % 4 : ℕ) : ℤ) * (((k % 4 : ℕ) : ℤ) + 1) / 2 =
          7 * ((k / 4 : ℕ) : ℤ) + 3 := by
        rw [hk]
        norm_num
      rw [hR, hk]
      refine Int.floor_eq_iff.mpr ⟨?_, ?_⟩ <;>
        simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat,
          Int.cast_zero, Int.cast_one] <;> linarith
    · have hR : 7 * ((k / 4 : ℕ) : ℤ) + ((k % 4 : ℕ) : ℤ) * (((k % 4 : ℕ) : ℤ) + 1) / 2 =
          7 * ((k / 4 : ℕ) : ℤ) + 6 := by
        rw [hk]
        norm_num
      rw [hR, hk]
      refine Int.floor_eq_iff.mpr ⟨?_, ?_⟩ <;>
        simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat,
          Int.cast_zero, Int.cast_one] <;> linarith
  have hb0 : A047283.P17203923763404339811.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 3, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5))
      (show (0 : ℕ) < ([0, 1, 3, 6, 7] : List ℤ).length by decide)
    simpa [A047283.P17203923763404339811.a] using h
  have hb1 : A047283.P17203923763404339811.a 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 3, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5))
      (show (1 : ℕ) < ([0, 1, 3, 6, 7] : List ℤ).length by decide)
    simpa [A047283.P17203923763404339811.a] using h
  have hb2 : A047283.P17203923763404339811.a 2 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 3, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5))
      (show (2 : ℕ) < ([0, 1, 3, 6, 7] : List ℤ).length by decide)
    simpa [A047283.P17203923763404339811.a] using h
  have hb3 : A047283.P17203923763404339811.a 3 = 6 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 3, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5))
      (show (3 : ℕ) < ([0, 1, 3, 6, 7] : List ℤ).length by decide)
    simpa [A047283.P17203923763404339811.a] using h
  have hb4 : A047283.P17203923763404339811.a 4 = 7 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 3, 6, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 4) - a (n - 5))
      (show (4 : ℕ) < ([0, 1, 3, 6, 7] : List ℤ).length by decide)
    simpa [A047283.P17203923763404339811.a] using h
  have hB : ∀ k : ℕ, A047283.P17203923763404339811.a k =
      7 * ((k / 4 : ℕ) : ℤ) + ((k % 4 : ℕ) : ℤ) * (((k % 4 : ℕ) : ℤ) + 1) / 2 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk5 : k < 5
      · interval_cases k <;> norm_num [hb0, hb1, hb2, hb3, hb4]
      · push_neg at hk5
        have hlt : k % 4 < 4 := Nat.mod_lt k (show 0 < 4 by norm_num)
        have hcase : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
        have hrec : A047283.P17203923763404339811.a k =
            A047283.P17203923763404339811.a (k - 1) +
            A047283.P17203923763404339811.a (k - 4) -
            A047283.P17203923763404339811.a (k - 5) := by
          have h := SequenceMachineLib.rec_of_le ([0, 1, 3, 6, 7] : List ℤ)
            (fun n a => a (n - 1) + a (n - 4) - a (n - 5))
            (show ([0, 1, 3, 6, 7] : List ℤ).length ≤ k by simpa using hk5)
          have h1 : k - 1 < k := by omega
          have h4 : k - 4 < k := by omega
          have h5 : k - 5 < k := by omega
          simpa [A047283.P17203923763404339811.a, h1, h4, h5] using h
        have ih1 := ih (k - 1) (by omega)
        have ih4 := ih (k - 4) (by omega)
        have ih5 := ih (k - 5) (by omega)
        rw [hrec, ih1, ih4, ih5]
        rcases hcase with hk | hk | hk | hk
        · have hm1 : (k - 1) % 4 = 3 := by omega
          have hm4 : (k - 4) % 4 = 0 := by omega
          have hm5 : (k - 5) % 4 = 3 := by omega
          rw [hk, hm1, hm4, hm5]
          omega
        · have hm1 : (k - 1) % 4 = 0 := by omega
          have hm4 : (k - 4) % 4 = 1 := by omega
          have hm5 : (k - 5) % 4 = 0 := by omega
          rw [hk, hm1, hm4, hm5]
          omega
        · have hm1 : (k - 1) % 4 = 1 := by omega
          have hm4 : (k - 4) % 4 = 2 := by omega
          have hm5 : (k - 5) % 4 = 1 := by omega
          rw [hk, hm1, hm4, hm5]
          omega
        · have hm1 : (k - 1) % 4 = 2 := by omega
          have hm4 : (k - 4) % 4 = 3 := by omega
          have hm5 : (k - 5) % 4 = 2 := by omega
          rw [hk, hm1, hm4, hm5]
          omega
  have hfinal : A047283 (n + 1) =
      A047283.P17203923763404339811.a n := rfl
  rw [hfinal, hL n, hB n]
