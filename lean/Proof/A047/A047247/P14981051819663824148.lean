import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `fp[lcm(2, n+1)-2]+n` -/
theorem A047247.P14981051819663824148.correct : A047247.P14981051819663824148.Spec := by
  intro n
  have ha0 : A047247.P1831666042334594370.a 0 = 2 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [2, 3, 4, 5] (fun n a => a (n - 4) + 6)
      (show (0 : ℕ) < [2, 3, 4, 5].length by decide)
    simpa [A047247.P1831666042334594370.a] using h
  have ha1 : A047247.P1831666042334594370.a 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [2, 3, 4, 5] (fun n a => a (n - 4) + 6)
      (show (1 : ℕ) < [2, 3, 4, 5].length by decide)
    simpa [A047247.P1831666042334594370.a] using h
  have ha2 : A047247.P1831666042334594370.a 2 = 4 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [2, 3, 4, 5] (fun n a => a (n - 4) + 6)
      (show (2 : ℕ) < [2, 3, 4, 5].length by decide)
    simpa [A047247.P1831666042334594370.a] using h
  have ha3 : A047247.P1831666042334594370.a 3 = 5 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [2, 3, 4, 5] (fun n a => a (n - 4) + 6)
      (show (3 : ℕ) < [2, 3, 4, 5].length by decide)
    simpa [A047247.P1831666042334594370.a] using h
  have hstep : ∀ k, A047247.P1831666042334594370.a (k + 4) =
      A047247.P1831666042334594370.a k + 6 := by
    intro k
    have h := SequenceMachineLib.rec_of_le (α := ℕ) [2, 3, 4, 5] (fun n a => a (n - 4) + 6)
      (show [2, 3, 4, 5].length ≤ k + 4 from Nat.le_add_left 4 k)
    simpa [A047247.P1831666042334594370.a] using h
  have hbform : ∀ m, A047247.P1831666042334594370.a (4 * m) = 6 * m + 2 ∧
      A047247.P1831666042334594370.a (4 * m + 1) = 6 * m + 3 ∧
      A047247.P1831666042334594370.a (4 * m + 2) = 6 * m + 4 ∧
      A047247.P1831666042334594370.a (4 * m + 3) = 6 * m + 5 := by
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
          rw [e, hstep (4 * m), ih0]
          omega
        · have e : 4 * (m + 1) + 1 = (4 * m + 1) + 4 := by ring
          rw [e, hstep (4 * m + 1), ih1]
          omega
        · have e : 4 * (m + 1) + 2 = (4 * m + 2) + 4 := by ring
          rw [e, hstep (4 * m + 2), ih2]
          omega
        · have e : 4 * (m + 1) + 3 = (4 * m + 3) + 4 := by ring
          rw [e, hstep (4 * m + 3), ih3]
          omega
  have hbgen : ∀ m r, r < 4 →
      A047247.P1831666042334594370.a (4 * m + r) = 6 * m + r + 2 := by
    intro m r hr
    interval_cases r
    · simpa using (hbform m).1
    · simpa using (hbform m).2.1
    · simpa using (hbform m).2.2.1
    · simpa using (hbform m).2.2.2
  obtain ⟨m, r, hr, hn⟩ : ∃ m r, r < 4 ∧ n = 4 * m + r := by
    refine ⟨n / 4, n % 4, Nat.mod_lt _ (by norm_num), ?_⟩
    have h := Nat.div_add_mod n 4
    omega
  have hb_n : A047247.P1831666042334594370.a n = 6 * m + r + 2 := by
    rw [hn]
    exact hbgen m r hr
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
  have hf1 : ∀ j, P14981051819663824148.f1 j = (Nat.lcm 2 (j + 1) : ℤ) - 2 := by
    intro j
    simp [P14981051819663824148.f1]
  have hf1_even : ∀ j, Even j → P14981051819663824148.f1 j = 2 * (j : ℤ) := by
    intro j hj
    obtain ⟨k, hk⟩ := hj
    have hodd : Odd (j + 1) := ⟨k, by omega⟩
    rw [hf1 j, hlcm_odd (j + 1) hodd]
    push_cast
    ring
  have hf1_odd : ∀ j, Odd j → P14981051819663824148.f1 j = (j : ℤ) - 1 := by
    intro j hj
    obtain ⟨k, hk⟩ := hj
    have hev : Even (j + 1) := ⟨k + 1, by omega⟩
    rw [hf1 j, hlcm_even (j + 1) hev]
    push_cast
    ring
  have hev0 : Even (2 * m + 2) := ⟨m + 1, by ring⟩
  have hp_b : (n : ℤ) < P14981051819663824148.f1 (2 * m + 2) := by
    rw [hf1_even (2 * m + 2) hev0]
    omega
  have hp_min : ∀ j, j < 2 * m + 2 →
      ¬ ((n : ℤ) < P14981051819663824148.f1 j) := by
    intro j hj hp
    rcases Nat.even_or_odd j with hev | hodd
    · rw [hf1_even j hev] at hp
      obtain ⟨k, hk⟩ := hev
      omega
    · rw [hf1_odd j hodd] at hp
      omega
  have hcount_zero : ∀ t : ℕ, (∀ j, j < t → ¬ ((n : ℤ) < P14981051819663824148.f1 j)) →
      Nat.count (fun j => (n : ℤ) < P14981051819663824148.f1 j) t = 0 := by
    intro t
    induction t with
    | zero =>
        intro _
        simp
    | succ t ih =>
        intro h
        have ht : ¬ ((n : ℤ) < P14981051819663824148.f1 t) := h t (by omega)
        have ih' := ih (fun j hj => h j (by omega))
        simp [Nat.count_succ, ih', ht]
  have hcount : Nat.count (fun j => (n : ℤ) < P14981051819663824148.f1 j)
      (2 * m + 2) = 0 :=
    hcount_zero _ hp_min
  have hnth : Nat.nth (fun j => (n : ℤ) < P14981051819663824148.f1 j) 0 =
      2 * m + 2 := by
    have h := Nat.nth_count (p := fun j => (n : ℤ) < P14981051819663824148.f1 j) hp_b
    rw [hcount] at h
    exact h
  have hnth0 : SequenceMachineLib.nth (fun j => (n : ℤ) < P14981051819663824148.f1 j) 0 =
      2 * m + 2 := by
    rw [SequenceMachineLib.nth_eq]
    exact hnth
  have hRHS : A047247 (n + 1) =
      ((A047247.P1831666042334594370.a n : ℤ)) := by
    simp [A047247]
  have hnat_eq : 2 * m + 2 + n = A047247.P1831666042334594370.a n := by
    omega
  simp only [P14981051819663824148.a, SequenceMachineLib.memo_apply]
  rw [hnth0, hRHS, hnat_eq]
