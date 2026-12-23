import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `fp[lcm(2, n+1)]+n` -/
theorem A047260.P10173231866810353877.correct : A047260.P10173231866810353877.Spec := by
  intro n
  have hf_even : ∀ s : ℕ, P10173231866810353877.f1 (2 * s) = 4 * s + 2 := by
    intro s
    have hgcd : Nat.gcd 2 (2 * s + 1) = 1 := by
      have hdvd2 : Nat.gcd 2 (2 * s + 1) ∣ 2 := Nat.gcd_dvd_left _ _
      have hdvdodd : Nat.gcd 2 (2 * s + 1) ∣ 2 * s + 1 := Nat.gcd_dvd_right _ _
      have hpos : 0 < Nat.gcd 2 (2 * s + 1) := by
        apply Nat.gcd_pos_of_pos_left
        norm_num
      have hle : Nat.gcd 2 (2 * s + 1) ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd2
      obtain ⟨a, ha⟩ := hdvd2
      obtain ⟨b, hb⟩ := hdvdodd
      have hcase : Nat.gcd 2 (2 * s + 1) = 1 ∨ Nat.gcd 2 (2 * s + 1) = 2 := by omega
      rcases hcase with h | h
      · exact h
      · rw [h] at ha hb; omega
    show Nat.lcm 2 (2 * s + 1) = 4 * s + 2
    have hmul := Nat.gcd_mul_lcm 2 (2 * s + 1)
    rw [hgcd] at hmul
    omega
  have hf_odd : ∀ s : ℕ, P10173231866810353877.f1 (2 * s + 1) = 2 * s + 2 := by
    intro s
    have hgcd : Nat.gcd 2 (2 * s + 2) = 2 := by
      have hdvd2 : Nat.gcd 2 (2 * s + 2) ∣ 2 := Nat.gcd_dvd_left _ _
      have hpos : 0 < Nat.gcd 2 (2 * s + 2) := by
        apply Nat.gcd_pos_of_pos_left
        norm_num
      have hle : Nat.gcd 2 (2 * s + 2) ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd2
      have h2dvd : 2 ∣ Nat.gcd 2 (2 * s + 2) := by
        apply Nat.dvd_gcd
        · exact dvd_refl 2
        · exact ⟨s + 1, by ring⟩
      obtain ⟨k, hk⟩ := h2dvd
      omega
    show Nat.lcm 2 ((2 * s + 1) + 1) = 2 * s + 2
    have heq : (2 * s + 1) + 1 = 2 * s + 2 := by ring
    rw [heq]
    have hmul := Nat.gcd_mul_lcm 2 (2 * s + 2)
    rw [hgcd] at hmul
    omega
  have hf_le : ∀ j : ℕ, P10173231866810353877.f1 j ≤ 2 * (j + 1) := by
    intro j
    show Nat.lcm 2 (j + 1) ≤ 2 * (j + 1)
    apply Nat.le_of_dvd (by omega)
    apply Nat.lcm_dvd
    · exact ⟨j + 1, by ring⟩
    · exact ⟨2, by ring⟩
  have hb0 : A047260.P13222535487743843889.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 4, 5] : List ℕ)
      (fun n a => a (n - 4) + 6) (n := 0) (by decide)
    simpa [A047260.P13222535487743843889.a] using h
  have hb1 : A047260.P13222535487743843889.a 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 4, 5] : List ℕ)
      (fun n a => a (n - 4) + 6) (n := 1) (by decide)
    simpa [A047260.P13222535487743843889.a] using h
  have hb2 : A047260.P13222535487743843889.a 2 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 4, 5] : List ℕ)
      (fun n a => a (n - 4) + 6) (n := 2) (by decide)
    simpa [A047260.P13222535487743843889.a] using h
  have hb3 : A047260.P13222535487743843889.a 3 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 4, 5] : List ℕ)
      (fun n a => a (n - 4) + 6) (n := 3) (by decide)
    simpa [A047260.P13222535487743843889.a] using h
  have hb_step : ∀ m : ℕ, 4 ≤ m →
      A047260.P13222535487743843889.a m =
        A047260.P13222535487743843889.a (m - 4) + 6 := by
    intro m hm
    have hlt : m - 4 < m := by omega
    have h := SequenceMachineLib.rec_of_le ([0, 1, 4, 5] : List ℕ)
      (fun n a => a (n - 4) + 6) (n := m) (by simpa using hm)
    show SequenceMachineLib.rec [0, 1, 4, 5] (fun n a => a (n - 4) + 6) m =
      SequenceMachineLib.rec [0, 1, 4, 5] (fun n a => a (n - 4) + 6) (m - 4) + 6
    rw [h]
    simp [hlt]
  have hBgen : ∀ m : ℕ,
      A047260.P13222535487743843889.a m = m + 2 * ((m + 2) / 4) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases hm : m < 4
      · interval_cases m
        · rw [hb0]
        · rw [hb1]
        · rw [hb2]
        · rw [hb3]
      · have hm4 : 4 ≤ m := by omega
        rw [hb_step m hm4, ih (m - 4) (by omega)]
        have hdiv : (m + 2) / 4 = ((m - 4) + 2) / 4 + 1 := by omega
        omega
  set c := 2 * ((n + 2) / 4) with hc_def
  have hdecomp := Nat.div_add_mod (n + 2) 4
  have hmodlt : (n + 2) % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have hc_le : c ≤ n := by omega
  have h2c_le : 2 * c ≤ n + 2 := by omega
  have hc_lt : n < 2 * (c + 1) := by omega
  have hc_form : ∃ s : ℕ, c = 2 * s := ⟨(n + 2) / 4, hc_def⟩
  obtain ⟨t0, ht0⟩ := hc_form
  have hp0 : n < P10173231866810353877.f1 c := by
    rw [ht0, hf_even t0]
    omega
  have hcount : Nat.count (fun j : ℕ => n < P10173231866810353877.f1 j) c = 0 := by
    rw [Nat.count_eq_card_filter_range]
    have hfilt : Finset.filter (fun j : ℕ => n < P10173231866810353877.f1 j)
        (Finset.range c) = ∅ := by
      ext j
      constructor
      · intro hj
        rw [Finset.mem_filter, Finset.mem_range] at hj
        obtain ⟨hjlt, hjp⟩ := hj
        have hle : P10173231866810353877.f1 j ≤ n := by
          rcases Nat.even_or_odd j with hev | hod
          · obtain ⟨s, hs⟩ := hev
            have hfbound := hf_le j
            omega
          · obtain ⟨s, hs⟩ := hod
            have hfj : P10173231866810353877.f1 j = j + 1 := by
              rw [hs, hf_odd s]
            omega
        omega
      · intro hj
        simp at hj
    rw [hfilt]
    simp
  have hnth : Nat.nth (fun j : ℕ => n < P10173231866810353877.f1 j) 0 = c := by
    have h := Nat.nth_count (p := fun j : ℕ => n < P10173231866810353877.f1 j) hp0
    rwa [hcount] at h
  have ha_eq : P10173231866810353877.a n = c + n := by
    show SequenceMachineLib.nth (fun j : ℕ => n < P10173231866810353877.f1 j) 0 + n = c + n
    rw [SequenceMachineLib.nth_eq, hnth]
  have hBn : A047260.P13222535487743843889.a n = c + n := by
    have h := hBgen n
    rw [hc_def]
    omega
  have hRHS : A047260 (n + 1) =
      ((A047260.P13222535487743843889.a n : ℕ) : ℤ) := by
    unfold A047260
    simp
  rw [ha_eq, hRHS, hBn]
