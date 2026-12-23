import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[A342446(a(n-1))]` with `a(0)=0` -/
theorem A047384.P12627360807940497711.correct : A047384.P12627360807940497711.Spec := by
  intro n
  have hrpow4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
    have hsq : ((4 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (2 : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast ((4 : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
      norm_num
    have hnn : (0 : ℝ) ≤ (4 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by norm_num) _
    have hfactor : (((4 : ℝ) ^ (1 / 2 : ℝ)) - 2) * (((4 : ℝ) ^ (1 / 2 : ℝ)) + 2) = 0 := by
      linear_combination hsq
    rcases mul_eq_zero.mp hfactor with h | h
    · linarith
    · linarith
  have hsqrt : ∀ n a : ℕ, a * a ≤ n → n < (a + 1) * (a + 1) → Nat.sqrt n = a := by
    intro n a h1 h2
    apply le_antisymm
    · by_contra h
      push_neg at h
      have hle : (a + 1) * (a + 1) ≤ Nat.sqrt n * Nat.sqrt n :=
        Nat.mul_le_mul (by omega) (by omega)
      have hle2 := Nat.sqrt_le n
      omega
    · by_contra h
      push_neg at h
      have hlt := Nat.lt_succ_sqrt n
      simp only [Nat.succ_eq_add_one] at hlt
      have hle : (Nat.sqrt n + 1) * (Nat.sqrt n + 1) ≤ a * a :=
        Nat.mul_le_mul (by omega) (by omega)
      omega
  have hs1 : Nat.sqrt 1 = 1 := hsqrt 1 1 (by norm_num) (by norm_num)
  have hs9 : Nat.sqrt 9 = 3 := hsqrt 9 3 (by norm_num) (by norm_num)
  have hs17 : Nat.sqrt 17 = 4 := hsqrt 17 4 (by norm_num) (by norm_num)
  have hs33 : Nat.sqrt 33 = 5 := hsqrt 33 5 (by norm_num) (by norm_num)
  have hr0 : SequenceMachineLib.triRow 0 = 0 := by
    unfold SequenceMachineLib.triRow
    show (Nat.sqrt 1 - 1) / 2 = 0
    rw [hs1]
  have hr1 : SequenceMachineLib.triRow 1 = 1 := by
    unfold SequenceMachineLib.triRow
    show (Nat.sqrt 9 - 1) / 2 = 1
    rw [hs9]
  have hr2 : SequenceMachineLib.triRow 2 = 1 := by
    unfold SequenceMachineLib.triRow
    show (Nat.sqrt 17 - 1) / 2 = 1
    rw [hs17]
  have hr4 : SequenceMachineLib.triRow 4 = 2 := by
    unfold SequenceMachineLib.triRow
    show (Nat.sqrt 33 - 1) / 2 = 2
    rw [hs33]
  have hc0 : SequenceMachineLib.triCol 0 = 0 := by
    unfold SequenceMachineLib.triCol
    rw [hr0]
  have hc1 : SequenceMachineLib.triCol 1 = 0 := by
    unfold SequenceMachineLib.triCol
    rw [hr1]
  have hc2 : SequenceMachineLib.triCol 2 = 1 := by
    unfold SequenceMachineLib.triCol
    rw [hr2]
  have hc4 : SequenceMachineLib.triCol 4 = 1 := by
    unfold SequenceMachineLib.triCol
    rw [hr4]
  have hA0 : A342446 0 = 1 := by
    have hform0 : ⌊(4 / 3 : ℝ)⌋ = 1 := by norm_num
    simp only [A342446, A342446.P5573530397423340709.a, SequenceMachineLib.memo_apply, hr0, hc0]
    convert hform0 using 1
    norm_num
  have hA1 : A342446 1 = 4 := by
    have hform1 : ⌊(4 : ℝ)⌋ = 4 := by norm_num
    simp only [A342446, A342446.P5573530397423340709.a, SequenceMachineLib.memo_apply, hr1, hc1]
    convert hform1 using 1
    norm_num [hrpow4]
  have hA2 : A342446 2 = 1 := by
    have hform2 : ⌊(4 / 3 : ℝ) ^ (1 / 2 : ℝ)⌋ = 1 := by
      rw [Int.floor_eq_iff]
      refine ⟨?_, ?_⟩
      · have hle : (1 : ℝ) ^ (1 / 2 : ℝ) ≤ (4 / 3 : ℝ) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
        simpa using hle
      · have hlt : (4 / 3 : ℝ) ^ (1 / 2 : ℝ) < (4 : ℝ) ^ (1 / 2 : ℝ) :=
          Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
        rw [hrpow4] at hlt
        simp only [Int.cast_one]
        linarith
    simp only [A342446, A342446.P5573530397423340709.a, SequenceMachineLib.memo_apply, hr2, hc2]
    convert hform2 using 1
    norm_num
  have hA4 : A342446 4 = 2 := by
    have hform4 : ⌊(2 : ℝ)⌋ = 2 := by norm_num
    simp only [A342446, A342446.P5573530397423340709.a, SequenceMachineLib.memo_apply, hr4, hc4]
    convert hform4 using 1
    norm_num [hrpow4]
  have hf0 : P12627360807940497711.f1 0 = 0 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([0] : List ℤ)
      (fun n f1 => A342446 (f1 (n - 1)).toNat) 0 (by decide)
    simpa [P12627360807940497711.f1] using h
  have hrec : ∀ k : ℕ, 1 ≤ k → P12627360807940497711.f1 k =
      A342446 (P12627360807940497711.f1 (k - 1)).toNat := by
    intro k hk
    have h := @SequenceMachineLib.rec_of_le ℤ _ ([0] : List ℤ)
      (fun n f1 => A342446 (f1 (n - 1)).toNat) k (by simpa using hk)
    have hlt : k - 1 < k := by omega
    simpa [P12627360807940497711.f1, hlt] using h
  have hf : ∀ k : ℕ, P12627360807940497711.f1 k =
      if k = 0 then (0 : ℤ) else if k % 3 = 1 then 1 else if k % 3 = 2 then 4 else 2 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk0 : k = 0
      · subst hk0
        simp [hf0]
      · have hkpos : 1 ≤ k := by omega
        rw [hrec k hkpos, ih (k - 1) (by omega)]
        by_cases h1 : k % 3 = 1
        · by_cases hk1 : k = 1
          · subst hk1
            simp [hA0]
          · have hm1 : (k - 1) % 3 = 0 := by omega
            have hne : k - 1 ≠ 0 := by omega
            simp [hm1, hne, hk0, h1, hA2]
        · by_cases h2 : k % 3 = 2
          · have hm1 : (k - 1) % 3 = 1 := by omega
            have hne : k - 1 ≠ 0 := by omega
            simp [hm1, hne, hk0, h1, h2, hA1]
          · have hm1 : (k - 1) % 3 = 2 := by omega
            have hne : k - 1 ≠ 0 := by omega
            simp [hm1, hne, hk0, h1, h2, hA4]
  have hB0 : P10593190463419592005.a 0 = 0 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([0, 1, 5, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 0 (by decide)
    simpa [P10593190463419592005.a] using h
  have hB1 : P10593190463419592005.a 1 = 1 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([0, 1, 5, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 1 (by decide)
    simpa [P10593190463419592005.a] using h
  have hB2 : P10593190463419592005.a 2 = 5 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([0, 1, 5, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 2 (by decide)
    simpa [P10593190463419592005.a] using h
  have hB3 : P10593190463419592005.a 3 = 7 := by
    have h := @SequenceMachineLib.rec_of_lt ℤ _ ([0, 1, 5, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) 3 (by decide)
    simpa [P10593190463419592005.a] using h
  have hBrec : ∀ k : ℕ, 4 ≤ k → P10593190463419592005.a k =
      P10593190463419592005.a (k - 1) + P10593190463419592005.a (k - 3) -
        P10593190463419592005.a (k - 4) := by
    intro k hk
    have h := @SequenceMachineLib.rec_of_le ℤ _ ([0, 1, 5, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) k (by simpa using hk)
    have h1 : k - 1 < k := by omega
    have h3 : k - 3 < k := by omega
    have h4 : k - 4 < k := by omega
    simpa [P10593190463419592005.a, h1, h3, h4] using h
  have hB : ∀ n : ℕ, P10593190463419592005.a n =
      7 * ((n / 3 : ℕ) : ℤ) + (if n % 3 = 1 then (1 : ℤ) else if n % 3 = 2 then 5 else 0) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 4
      · interval_cases n <;> simp [hB0, hB1, hB2, hB3] <;> norm_num
      · have hn4 : 4 ≤ n := by omega
        rw [hBrec n hn4, ih (n - 1) (by omega), ih (n - 3) (by omega), ih (n - 4) (by omega)]
        have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
        rcases hmod with hm | hm | hm
        · have hm1 : (n - 1) % 3 = 2 := by omega
          have hm3 : (n - 3) % 3 = 0 := by omega
          have hm4 : (n - 4) % 3 = 2 := by omega
          have hd1 : (((n - 1) / 3 : ℕ) : ℤ) = ((n / 3 : ℕ) : ℤ) - 1 := by omega
          have hd3 : (((n - 3) / 3 : ℕ) : ℤ) = ((n / 3 : ℕ) : ℤ) - 1 := by omega
          have hd4 : (((n - 4) / 3 : ℕ) : ℤ) = ((n / 3 : ℕ) : ℤ) - 2 := by omega
          simp [hm, hm1, hm3, hm4, hd1, hd3, hd4] <;> ring
        · have hm1 : (n - 1) % 3 = 0 := by omega
          have hm3 : (n - 3) % 3 = 1 := by omega
          have hm4 : (n - 4) % 3 = 0 := by omega
          have hd1 : (((n - 1) / 3 : ℕ) : ℤ) = ((n / 3 : ℕ) : ℤ) := by omega
          have hd3 : (((n - 3) / 3 : ℕ) : ℤ) = ((n / 3 : ℕ) : ℤ) - 1 := by omega
          have hd4 : (((n - 4) / 3 : ℕ) : ℤ) = ((n / 3 : ℕ) : ℤ) - 1 := by omega
          simp [hm, hm1, hm3, hm4, hd1, hd3, hd4] <;> ring
        · have hm1 : (n - 1) % 3 = 1 := by omega
          have hm3 : (n - 3) % 3 = 2 := by omega
          have hm4 : (n - 4) % 3 = 1 := by omega
          have hd1 : (((n - 1) / 3 : ℕ) : ℤ) = ((n / 3 : ℕ) : ℤ) := by omega
          have hd3 : (((n - 3) / 3 : ℕ) : ℤ) = ((n / 3 : ℕ) : ℤ) - 1 := by omega
          have hd4 : (((n - 4) / 3 : ℕ) : ℤ) = ((n / 3 : ℕ) : ℤ) - 1 := by omega
          simp [hm, hm1, hm3, hm4, hd1, hd3, hd4] <;> ring
  have ha_eq : ∀ m : ℕ, P12627360807940497711.a m =
      ∑ j ∈ Finset.range (m + 1), P12627360807940497711.f1 j := by
    intro m
    simp only [P12627360807940497711.a, SequenceMachineLib.memo_apply]
  have hsumf : ∀ m : ℕ, (∑ j ∈ Finset.range (m + 1), P12627360807940497711.f1 j) =
      7 * ((m / 3 : ℕ) : ℤ) + (if m % 3 = 1 then (1 : ℤ) else if m % 3 = 2 then 5 else 0) := by
    intro m
    induction m with
    | zero =>
      simp [hf0]
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, hf (m + 1)]
      have hcase : (m + 1) % 3 = 0 ∨ (m + 1) % 3 = 1 ∨ (m + 1) % 3 = 2 := by omega
      rcases hcase with hc | hc | hc
      · have hm : m % 3 = 2 := by omega
        have hd : (((m + 1) / 3 : ℕ) : ℤ) = ((m / 3 : ℕ) : ℤ) + 1 := by omega
        simp [hc, hm, hd] <;> ring
      · have hm : m % 3 = 0 := by omega
        have hd : (((m + 1) / 3 : ℕ) : ℤ) = ((m / 3 : ℕ) : ℤ) := by omega
        simp [hc, hm, hd] <;> ring
      · have hm : m % 3 = 1 := by omega
        have hd : (((m + 1) / 3 : ℕ) : ℤ) = ((m / 3 : ℕ) : ℤ) := by omega
        simp [hc, hm, hd] <;> ring
  simp only [A047384, Nat.add_sub_cancel]
  rw [ha_eq n, hsumf n, hB n]
