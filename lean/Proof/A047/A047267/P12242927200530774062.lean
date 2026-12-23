import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `fp[lcm(3, n+1)/3]+n` -/
theorem A047267.P12242927200530774062.correct : A047267.P12242927200530774062.Spec := by
  intro n
  have ha0 : A047267.P9445888636316524669.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 2, 5, 6]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
      (show (0 : ℕ) < [0, 2, 5, 6].length by decide)
    simpa [A047267.P9445888636316524669.a] using h
  have ha1 : A047267.P9445888636316524669.a 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 2, 5, 6]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
      (show (1 : ℕ) < [0, 2, 5, 6].length by decide)
    simpa [A047267.P9445888636316524669.a] using h
  have ha2 : A047267.P9445888636316524669.a 2 = 5 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 2, 5, 6]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
      (show (2 : ℕ) < [0, 2, 5, 6].length by decide)
    simpa [A047267.P9445888636316524669.a] using h
  have ha3 : A047267.P9445888636316524669.a 3 = 6 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 2, 5, 6]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
      (show (3 : ℕ) < [0, 2, 5, 6].length by decide)
    simpa [A047267.P9445888636316524669.a] using h
  have hrec : ∀ k, A047267.P9445888636316524669.a (k + 4) =
      A047267.P9445888636316524669.a (k + 3) +
        A047267.P9445888636316524669.a (k + 1) -
        A047267.P9445888636316524669.a k := by
    intro k
    have h := SequenceMachineLib.rec_of_le (α := ℤ) [0, 2, 5, 6]
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4))
      (show [0, 2, 5, 6].length ≤ k + 4 by simp)
    simpa [A047267.P9445888636316524669.a,
      show k + 4 - 1 = k + 3 by omega,
      show k + 4 - 3 = k + 1 by omega,
      show k + 4 - 4 = k by omega,
      show k + 3 < k + 4 by omega,
      show k + 1 < k + 4 by omega,
      show k < k + 4 by omega] using h
  have hper : ∀ m, A047267.P9445888636316524669.a (m + 3) =
      A047267.P9445888636316524669.a m + 6 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
        by_cases hm : m = 0
        · subst hm
          have hz : A047267.P9445888636316524669.a 3 =
              A047267.P9445888636316524669.a 0 + 6 := by simp [ha0, ha3]
          simpa using hz
        · obtain ⟨t, rfl⟩ : ∃ t, m = t + 1 := ⟨m - 1, by omega⟩
          have iht := ih t (by omega)
          have hrt := hrec t
          have e : t + 1 + 3 = t + 4 := by omega
          rw [e, hrt, iht]
          ring
  have hbform : ∀ m, A047267.P9445888636316524669.a (3 * m) = 6 * (m : ℤ) ∧
      A047267.P9445888636316524669.a (3 * m + 1) = 6 * (m : ℤ) + 2 ∧
      A047267.P9445888636316524669.a (3 * m + 2) = 6 * (m : ℤ) + 5 := by
    intro m
    induction m with
    | zero =>
        refine ⟨?_, ?_, ?_⟩
        · simpa using ha0
        · simpa using ha1
        · simpa using ha2
    | succ m ih =>
        obtain ⟨ih0, ih1, ih2⟩ := ih
        refine ⟨?_, ?_, ?_⟩
        · have e : 3 * (m + 1) = 3 * m + 3 := by ring
          rw [e, hper (3 * m), ih0]
          push_cast
          ring
        · have e : 3 * (m + 1) + 1 = (3 * m + 1) + 3 := by ring
          rw [e, hper (3 * m + 1), ih1]
          push_cast
          ring
        · have e : 3 * (m + 1) + 2 = (3 * m + 2) + 3 := by ring
          rw [e, hper (3 * m + 2), ih2]
          push_cast
          ring
  have hprime3 : Nat.Prime 3 := by norm_num
  have hgcd_of_dvd : ∀ m, 3 ∣ m → Nat.gcd 3 m = 3 := by
    intro m hm
    have hgpos : 0 < Nat.gcd 3 m := by
      by_contra hcon
      push Not at hcon
      have hz : Nat.gcd 3 m = 0 := by omega
      rw [Nat.gcd_eq_zero_iff] at hz
      exact absurd hz.1 (by decide)
    apply le_antisymm
    · exact Nat.le_of_dvd (by norm_num) (Nat.gcd_dvd_left 3 m)
    · exact Nat.le_of_dvd hgpos (Nat.dvd_gcd dvd_rfl hm)
  have hgcd_of_ndvd : ∀ m, ¬ 3 ∣ m → Nat.gcd 3 m = 1 := by
    intro m hm
    have hcop : Nat.Coprime 3 m := (hprime3.coprime_iff_not_dvd).mpr hm
    exact hcop
  have hlcm_of_dvd : ∀ m, 3 ∣ m → Nat.lcm 3 m = m := by
    intro m hm
    have h := Nat.gcd_mul_lcm 3 m
    rw [hgcd_of_dvd m hm] at h
    omega
  have hlcm_of_ndvd : ∀ m, ¬ 3 ∣ m → Nat.lcm 3 m = 3 * m := by
    intro m hm
    have h := Nat.gcd_mul_lcm 3 m
    rw [hgcd_of_ndvd m hm] at h
    omega
  have hf1 : ∀ j, P12242927200530774062.f1 j = (Nat.lcm 3 (j + 1) : ℚ) / 3 := by
    intro j
    simp [P12242927200530774062.f1]
  have hf_of_dvd : ∀ j, 3 ∣ (j + 1) →
      P12242927200530774062.f1 j = ((j + 1 : ℕ) : ℚ) / 3 := by
    intro j hj
    rw [hf1 j, hlcm_of_dvd (j + 1) hj]
  have hf_of_ndvd : ∀ j, ¬ 3 ∣ (j + 1) →
      P12242927200530774062.f1 j = ((j + 1 : ℕ) : ℚ) := by
    intro j hj
    rw [hf1 j, hlcm_of_ndvd (j + 1) hj]
    push_cast
    ring
  have hf_le : ∀ j, P12242927200530774062.f1 j ≤ ((j + 1 : ℕ) : ℚ) := by
    intro j
    rcases Classical.em (3 ∣ (j + 1)) with hd | hd
    · rw [hf_of_dvd j hd]
      have hnn : (0 : ℚ) ≤ ((j + 1 : ℕ) : ℚ) := by
        exact_mod_cast Nat.zero_le (j + 1)
      linarith
    · rw [hf_of_ndvd j hd]
  have ha_def : ∀ nn, P12242927200530774062.a nn =
      SequenceMachineLib.nth (fun j => (nn : ℚ) < P12242927200530774062.f1 j) 0 + nn := by
    intro nn
    simp [P12242927200530774062.a]
  have hRHS : ∀ nn, A047267 (nn + 1) = A047267.P9445888636316524669.a nn := by
    intro nn
    simp [A047267]
  have hcount_zero : ∀ (nn m : ℕ),
      (∀ j, j < m → ¬ ((nn : ℚ) < P12242927200530774062.f1 j)) →
      Nat.count (fun j => (nn : ℚ) < P12242927200530774062.f1 j) m = 0 := by
    intro nn m
    induction m with
    | zero =>
        intro _
        simp
    | succ m ih =>
        intro h
        have hm : ¬ ((nn : ℚ) < P12242927200530774062.f1 m) := h m (by omega)
        have ih' := ih (fun j hj => h j (by omega))
        simp [Nat.count_succ, ih', hm]
  have hnth_of : ∀ (nn j0 : ℕ), (nn : ℚ) < P12242927200530774062.f1 j0 →
      (∀ j, j < j0 → ¬ ((nn : ℚ) < P12242927200530774062.f1 j)) →
      Nat.nth (fun j => (nn : ℚ) < P12242927200530774062.f1 j) 0 = j0 := by
    intro nn j0 hb hmin
    have hcount := hcount_zero nn j0 hmin
    have h := Nat.nth_count (p := fun j => (nn : ℚ) < P12242927200530774062.f1 j) hb
    rw [hcount] at h
    exact h
  have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hmod with hm | hm | hm
  · obtain ⟨k, hk⟩ : ∃ k, n = 3 * k := ⟨n / 3, by omega⟩
    have hnotdvd : ¬ 3 ∣ (n + 1) := by
      rw [hk]
      rintro ⟨t, ht⟩
      omega
    have hb : (n : ℚ) < P12242927200530774062.f1 n := by
      rw [hf_of_ndvd n hnotdvd]
      push_cast
      linarith
    have hmin : ∀ j, j < n → ¬ ((n : ℚ) < P12242927200530774062.f1 j) := by
      intro j hj hp
      have hle := hf_le j
      have h1 : ((j + 1 : ℕ) : ℚ) ≤ (n : ℚ) := by
        exact_mod_cast (show j + 1 ≤ n by omega)
      linarith
    have hnth := hnth_of n n hb hmin
    have hbform_n : A047267.P9445888636316524669.a n = 6 * (k : ℤ) := by
      rw [hk]
      exact (hbform k).1
    rw [ha_def n, SequenceMachineLib.nth_eq, hnth, hRHS n, hbform_n, hk]
    push_cast
    ring
  · obtain ⟨k, hk⟩ : ∃ k, n = 3 * k + 1 := ⟨n / 3, by omega⟩
    have hnotdvd : ¬ 3 ∣ (n + 1) := by
      rw [hk]
      rintro ⟨t, ht⟩
      omega
    have hb : (n : ℚ) < P12242927200530774062.f1 n := by
      rw [hf_of_ndvd n hnotdvd]
      push_cast
      linarith
    have hmin : ∀ j, j < n → ¬ ((n : ℚ) < P12242927200530774062.f1 j) := by
      intro j hj hp
      have hle := hf_le j
      have h1 : ((j + 1 : ℕ) : ℚ) ≤ (n : ℚ) := by
        exact_mod_cast (show j + 1 ≤ n by omega)
      linarith
    have hnth := hnth_of n n hb hmin
    have hbform_n : A047267.P9445888636316524669.a n = 6 * (k : ℤ) + 2 := by
      rw [hk]
      exact (hbform k).2.1
    rw [ha_def n, SequenceMachineLib.nth_eq, hnth, hRHS n, hbform_n, hk]
    push_cast
    ring
  · obtain ⟨k, hk⟩ : ∃ k, n = 3 * k + 2 := ⟨n / 3, by omega⟩
    have hnotdvd : ¬ 3 ∣ ((n + 1) + 1) := by
      rw [hk]
      rintro ⟨t, ht⟩
      omega
    have hb : (n : ℚ) < P12242927200530774062.f1 (n + 1) := by
      rw [hf_of_ndvd (n + 1) hnotdvd]
      push_cast
      linarith
    have hmin : ∀ j, j < n + 1 → ¬ ((n : ℚ) < P12242927200530774062.f1 j) := by
      intro j hj hp
      by_cases hjn : j = n
      · have hdvd : 3 ∣ (j + 1) := by
          rw [hjn, hk]
          exact ⟨k + 1, by ring⟩
        rw [hf_of_dvd j hdvd] at hp
        have hkn : (n : ℚ) = 3 * (k : ℚ) + 2 := by
          rw [hk]
          push_cast
          ring
        have hkj : (j : ℚ) = 3 * (k : ℚ) + 2 := by
          rw [hjn, hk]
          push_cast
          ring
        have hk0 : (0 : ℚ) ≤ (k : ℚ) := by
          exact_mod_cast Nat.zero_le k
        push_cast at hp
        linarith
      · have hjlt : j < n := by omega
        have hle := hf_le j
        have h1 : ((j + 1 : ℕ) : ℚ) ≤ (n : ℚ) := by
          exact_mod_cast (show j + 1 ≤ n by omega)
        linarith
    have hnth := hnth_of n (n + 1) hb hmin
    have hbform_n : A047267.P9445888636316524669.a n = 6 * (k : ℤ) + 5 := by
      rw [hk]
      exact (hbform k).2.2
    rw [ha_def n, SequenceMachineLib.nth_eq, hnth, hRHS n, hbform_n, hk]
    push_cast
    ring
