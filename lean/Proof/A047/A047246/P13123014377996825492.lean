import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `fp[lcm(2, n+1)+2]+n` -/
theorem A047246.P13123014377996825492.correct : A047246.P13123014377996825492.Spec := by
  intro n
  have ha0 : A047246.P8842605921146798613.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 1, 2, 3] (fun n a => a (n - 4) + 6)
      (show (0 : ℕ) < [0, 1, 2, 3].length by decide)
    simpa [A047246.P8842605921146798613.a] using h
  have ha1 : A047246.P8842605921146798613.a 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 1, 2, 3] (fun n a => a (n - 4) + 6)
      (show (1 : ℕ) < [0, 1, 2, 3].length by decide)
    simpa [A047246.P8842605921146798613.a] using h
  have ha2 : A047246.P8842605921146798613.a 2 = 2 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 1, 2, 3] (fun n a => a (n - 4) + 6)
      (show (2 : ℕ) < [0, 1, 2, 3].length by decide)
    simpa [A047246.P8842605921146798613.a] using h
  have ha3 : A047246.P8842605921146798613.a 3 = 3 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [0, 1, 2, 3] (fun n a => a (n - 4) + 6)
      (show (3 : ℕ) < [0, 1, 2, 3].length by decide)
    simpa [A047246.P8842605921146798613.a] using h
  have ha4 : ∀ k, A047246.P8842605921146798613.a (k + 4) =
      A047246.P8842605921146798613.a k + 6 := by
    intro k
    have h := SequenceMachineLib.rec_of_le (α := ℕ) [0, 1, 2, 3] (fun n a => a (n - 4) + 6)
      (show [0, 1, 2, 3].length ≤ k + 4 from Nat.le_add_left 4 k)
    simpa [A047246.P8842605921146798613.a] using h
  have hbform : ∀ m, A047246.P8842605921146798613.a (4 * m) = 6 * m ∧
      A047246.P8842605921146798613.a (4 * m + 1) = 6 * m + 1 ∧
      A047246.P8842605921146798613.a (4 * m + 2) = 6 * m + 2 ∧
      A047246.P8842605921146798613.a (4 * m + 3) = 6 * m + 3 := by
    intro m
    induction m with
    | zero =>
        refine ⟨?_, ?_, ?_, ?_⟩
        · simpa using ha0
        · simpa using ha1
        · simpa using ha2
        · simpa using ha3
    | succ m ih =>
        obtain ⟨ih0, ih1, ih2, ih3⟩ := ih
        refine ⟨?_, ?_, ?_, ?_⟩
        · have e : 4 * (m + 1) = 4 * m + 4 := by ring
          rw [e, ha4, ih0]
          omega
        · have e : 4 * (m + 1) + 1 = (4 * m + 1) + 4 := by ring
          rw [e, ha4, ih1]
          omega
        · have e : 4 * (m + 1) + 2 = (4 * m + 2) + 4 := by ring
          rw [e, ha4, ih2]
          omega
        · have e : 4 * (m + 1) + 3 = (4 * m + 3) + 4 := by ring
          rw [e, ha4, ih3]
          omega
  have hgcd_odd : ∀ x, Odd x → Nat.gcd 2 x = 1 := by
    intro x hx
    obtain ⟨k, hk⟩ := hx
    have hnot : ¬ 2 ∣ x := by
      rintro ⟨t, ht⟩
      omega
    have hcop : Nat.Coprime 2 x := (Nat.prime_two.coprime_iff_not_dvd).mpr hnot
    exact hcop
  have hlcm_odd : ∀ x, Odd x → Nat.lcm 2 x = 2 * x := by
    intro x hx
    have h := Nat.gcd_mul_lcm 2 x
    rw [hgcd_odd x hx] at h
    omega
  have hlcm_even : ∀ x, Even x → Nat.lcm 2 x = x := by
    intro x hx
    obtain ⟨k, hk⟩ := hx
    have hdvd : 2 ∣ x := ⟨k, by omega⟩
    have hgpos : 0 < Nat.gcd 2 x := by
      by_contra hcon
      push Not at hcon
      have hz : Nat.gcd 2 x = 0 := by omega
      rw [Nat.gcd_eq_zero_iff] at hz
      exact absurd hz.1 (by decide)
    have hgcd : Nat.gcd 2 x = 2 := by
      apply le_antisymm
      · exact Nat.le_of_dvd (by norm_num) (Nat.gcd_dvd_left 2 x)
      · exact Nat.le_of_dvd hgpos (Nat.dvd_gcd dvd_rfl hdvd)
    have h := Nat.gcd_mul_lcm 2 x
    rw [hgcd] at h
    omega
  have hf1_even : ∀ j, Even j → P13123014377996825492.f1 j = 2 * j + 4 := by
    intro j hj
    obtain ⟨k, hk⟩ := hj
    have hodd : Odd (j + 1) := ⟨k, by omega⟩
    have h1 : P13123014377996825492.f1 j = Nat.lcm 2 (j + 1) + 2 := by
      simp [P13123014377996825492.f1]
    rw [h1, hlcm_odd _ hodd]
    omega
  have hf1_odd : ∀ j, Odd j → P13123014377996825492.f1 j = j + 3 := by
    intro j hj
    obtain ⟨k, hk⟩ := hj
    have hev : Even (j + 1) := ⟨k + 1, by omega⟩
    have h1 : P13123014377996825492.f1 j = Nat.lcm 2 (j + 1) + 2 := by
      simp [P13123014377996825492.f1]
    calc P13123014377996825492.f1 j = Nat.lcm 2 (j + 1) + 2 := h1
      _ = (j + 1) + 2 := by rw [hlcm_even _ hev]
      _ = j + 3 := by omega
  have hp_b : n < P13123014377996825492.f1 (2 * (n / 4)) := by
    have hev : Even (2 * (n / 4)) := ⟨n / 4, by ring⟩
    rw [hf1_even _ hev]
    omega
  have hp_min : ∀ j, j < 2 * (n / 4) →
      ¬ (n < P13123014377996825492.f1 j) := by
    intro j hj hp
    rcases Nat.even_or_odd j with hev | hodd
    · rw [hf1_even j hev] at hp
      obtain ⟨k, hk⟩ := hev
      omega
    · rw [hf1_odd j hodd] at hp
      obtain ⟨k, hk⟩ := hodd
      omega
  have hcount_zero : ∀ m : ℕ, (∀ j, j < m → ¬ (n < P13123014377996825492.f1 j)) →
      Nat.count (fun j => n < P13123014377996825492.f1 j) m = 0 := by
    intro m
    induction m with
    | zero =>
        intro _
        simp
    | succ m ih =>
        intro h
        have hm : ¬ (n < P13123014377996825492.f1 m) := h m (by omega)
        have ih' := ih (fun j hj => h j (by omega))
        simp [Nat.count_succ, ih', hm]
  have hcount : Nat.count (fun j => n < P13123014377996825492.f1 j)
      (2 * (n / 4)) = 0 :=
    hcount_zero _ hp_min
  have hnth : Nat.nth (fun j => n < P13123014377996825492.f1 j) 0 =
      2 * (n / 4) := by
    have h := Nat.nth_count (p := fun j => n < P13123014377996825492.f1 j) hp_b
    rw [hcount] at h
    exact h
  have hnth0 : SequenceMachineLib.nth (fun j => n < P13123014377996825492.f1 j) 0 =
      2 * (n / 4) := by
    rw [SequenceMachineLib.nth_eq]
    exact hnth
  have hb_eq : A047246.P8842605921146798613.a n = 2 * (n / 4) + n := by
    have hcases : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases hcases with hr | hr | hr | hr
    · have hb1 := (hbform (n / 4)).1
      rw [show 4 * (n / 4) = n by omega] at hb1
      omega
    · have hb1 := (hbform (n / 4)).2.1
      rw [show 4 * (n / 4) + 1 = n by omega] at hb1
      omega
    · have hb1 := (hbform (n / 4)).2.2.1
      rw [show 4 * (n / 4) + 2 = n by omega] at hb1
      omega
    · have hb1 := (hbform (n / 4)).2.2.2
      rw [show 4 * (n / 4) + 3 = n by omega] at hb1
      omega
  have hRHS : A047246 (n + 1) =
      ((A047246.P8842605921146798613.a n : ℤ)) := by
    simp [A047246]
  simp only [P13123014377996825492.a, SequenceMachineLib.memo_apply]
  rw [hnth0, hRHS]
  exact_mod_cast hb_eq.symm
