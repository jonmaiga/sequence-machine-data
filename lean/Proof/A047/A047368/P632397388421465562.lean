import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `record[lcm(49, n+1)/49]-1` -/
theorem A047368.P632397388421465562.correct : A047368.P632397388421465562.Spec := by
  intro n
  have hnatBound : ∀ l : ℕ, Nat.lcm 49 (l + 1) ≤ 49 * (l + 1) := by
    intro l
    apply Nat.le_of_dvd (by omega)
    apply Nat.lcm_dvd
    · exact ⟨l + 1, by ring⟩
    · exact ⟨49, by ring⟩
  have hnatBound7 : ∀ j : ℕ, 7 ∣ j + 1 → Nat.lcm 49 (j + 1) ≤ 49 * ((j + 1) / 7) := by
    intro j hj
    obtain ⟨t, ht⟩ := hj
    have hdivt : (j + 1) / 7 = t := by omega
    have htpos : 0 < 49 * t := by omega
    rw [hdivt]
    apply Nat.le_of_dvd htpos
    apply Nat.lcm_dvd
    · exact ⟨t, by ring⟩
    · rw [ht]
      exact ⟨7, by ring⟩
  have hboundQ : ∀ l : ℕ, P632397388421465562.f1 l ≤ ((l + 1 : ℕ) : ℚ) := by
    intro l
    have hq : (Nat.lcm 49 (l + 1) : ℚ) ≤ 49 * ((l + 1 : ℕ) : ℚ) := by
      exact_mod_cast hnatBound l
    simp only [P632397388421465562.f1, SequenceMachineLib.memo_apply]
    linarith [hq]
  have hbound7Q : ∀ j : ℕ, 7 ∣ j + 1 → P632397388421465562.f1 j ≤ (j : ℚ) := by
    intro j hj
    have hq : (Nat.lcm 49 (j + 1) : ℚ) ≤ 49 * (((j + 1) / 7 : ℕ) : ℚ) := by
      exact_mod_cast hnatBound7 j hj
    obtain ⟨t, ht⟩ := hj
    have htlet : ((j + 1) / 7 : ℕ) ≤ j := by omega
    have htq : (((j + 1) / 7 : ℕ) : ℚ) ≤ (j : ℚ) := by exact_mod_cast htlet
    simp only [P632397388421465562.f1, SequenceMachineLib.memo_apply]
    linarith [hq, htq]
  have hf_eq : ∀ j : ℕ, ¬ 7 ∣ j + 1 → P632397388421465562.f1 j = ((j + 1 : ℕ) : ℚ) := by
    intro j hj
    have hcop7 : Nat.Coprime 7 (j + 1) :=
      (Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr hj
    have hcop49 : Nat.Coprime 49 (j + 1) := by
      have h := Nat.Coprime.pow_left 2 hcop7
      simpa using h
    have hgcd : Nat.gcd 49 (j + 1) = 1 := hcop49
    have hlcm := Nat.gcd_mul_lcm 49 (j + 1)
    rw [hgcd, Nat.one_mul] at hlcm
    simp only [P632397388421465562.f1, SequenceMachineLib.memo_apply]
    rw [hlcm]
    push_cast
    ring
  have hP : ∀ j : ℕ, (∀ l < j, P632397388421465562.f1 l < P632397388421465562.f1 j) ↔ ¬ 7 ∣ j + 1 := by
    intro j
    constructor
    · intro hjlt hdvd
      obtain ⟨t, ht⟩ := hdvd
      have hlt := hjlt (j - 1) (by omega)
      have hnotprev : ¬ 7 ∣ (j - 1) + 1 := by
        rintro ⟨s, hs⟩
        omega
      have hfeqprev := hf_eq (j - 1) hnotprev
      have hprev_eq : (j - 1) + 1 = j := by omega
      rw [hprev_eq] at hfeqprev
      have hb := hbound7Q j ⟨t, ht⟩
      rw [hfeqprev] at hlt
      linarith [hlt, hb]
    · intro hjnot l hl
      have hb := hboundQ l
      rw [hf_eq j hjnot]
      have hlt_nat : l + 1 < j + 1 := by omega
      have hltq : ((l + 1 : ℕ) : ℚ) < ((j + 1 : ℕ) : ℚ) := by exact_mod_cast hlt_nat
      linarith [hb, hltq]
  have hcount_gen : ∀ b : ℕ, Nat.count (fun j => ¬ 7 ∣ j + 1) b = b - b / 7 := by
    intro b
    induction b with
    | zero => simp
    | succ b ih =>
      by_cases hb : ¬ 7 ∣ b + 1
      · have hmod : (b + 1) % 7 ≠ 0 := by
          intro hz
          exact hb (Nat.dvd_of_mod_eq_zero hz)
        have hc : Nat.count (fun j => ¬ 7 ∣ j + 1) (b + 1) =
            Nat.count (fun j => ¬ 7 ∣ j + 1) b + 1 := by
          simp [Nat.count_succ, hb]
        rw [hc, ih]
        omega
      · have hdvd : 7 ∣ b + 1 := not_not.mp hb
        obtain ⟨t, ht⟩ := hdvd
        have hc : Nat.count (fun j => ¬ 7 ∣ j + 1) (b + 1) =
            Nat.count (fun j => ¬ 7 ∣ j + 1) b := by
          simp [Nat.count_succ, hb]
        rw [hc, ih]
        omega
  set m := 7 * (n / 6) + (n % 6) with hm_def
  have hQm : ¬ 7 ∣ m + 1 := by
    rintro ⟨t, ht⟩
    omega
  have hcountm : Nat.count (fun j => ¬ 7 ∣ j + 1) m = n := by
    rw [hcount_gen m, hm_def]
    omega
  have hnthQ : Nat.nth (fun j => ¬ 7 ∣ j + 1) n = m := by
    have h : Nat.nth (fun j => ¬ 7 ∣ j + 1) (Nat.count (fun j => ¬ 7 ∣ j + 1) m) = m :=
      Nat.nth_count hQm
    rw [hcountm] at h
    exact h
  have hnth : Nat.nth (fun j => ∀ l < j, P632397388421465562.f1 l < P632397388421465562.f1 j) n = m := by
    simp only [hP]
    exact hnthQ
  have hfloor : ⌊(7 * n : ℚ) / 6⌋ = (m : ℤ) := by
    rw [Int.floor_eq_iff]
    constructor
    · have hnat : 6 * m ≤ 7 * n := by omega
      have hq : (6 : ℚ) * (m : ℚ) ≤ 7 * (n : ℚ) := by exact_mod_cast hnat
      push_cast
      linarith [hq]
    · have hnat : 7 * n < 6 * (m + 1) := by omega
      have hq : (7 : ℚ) * (n : ℚ) < 6 * ((m : ℚ) + 1) := by exact_mod_cast hnat
      push_cast
      linarith [hq]
  simp only [P632397388421465562.a, SequenceMachineLib.memo_apply, A047368, P644137771034393929.a]
  rw [SequenceMachineLib.nth_eq, hnth]
  have hnn : n + 1 - 1 = n := by omega
  rw [hnn, hfloor, hf_eq m hQm]
  push_cast
  ring
