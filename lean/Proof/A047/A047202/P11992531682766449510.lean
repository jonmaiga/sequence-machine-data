import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `lt[n², lcm(5, n-n²)]` -/
theorem A047202.P11992531682766449510.correct : A047202.P11992531682766449510.Spec := by
  intro n
  have hb : ∀ n, A047202.P12705462691346672858.a n =
      ((5 * (n / 3) + 2 + n % 3 : ℕ) : ℤ) := by
    intro n
    induction n using Nat.strong_induction_on
    rename_i n IH
    by_cases hn : n < 4
    · show SequenceMachineLib.rec ([2, 3, 4, 7] : List ℤ)
        (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) n =
        ((5 * (n / 3) + 2 + n % 3 : ℕ) : ℤ)
      have hlen : n < ([2, 3, 4, 7] : List ℤ).length := by simpa using hn
      rw [SequenceMachineLib.rec_of_lt _ _ hlen]
      interval_cases n <;> rfl
    · have h4 : 4 ≤ n := by omega
      show SequenceMachineLib.rec ([2, 3, 4, 7] : List ℤ)
        (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) n =
        ((5 * (n / 3) + 2 + n % 3 : ℕ) : ℤ)
      have hlen : ([2, 3, 4, 7] : List ℤ).length ≤ n := by simpa using h4
      rw [SequenceMachineLib.rec_of_le _ _ hlen]
      show (if n - 1 < n then A047202.P12705462691346672858.a (n - 1) else 0) +
          (if n - 3 < n then A047202.P12705462691346672858.a (n - 3) else 0) -
          (if n - 4 < n then A047202.P12705462691346672858.a (n - 4) else 0) =
        ((5 * (n / 3) + 2 + n % 3 : ℕ) : ℤ)
      rw [if_pos (show n - 1 < n by omega), if_pos (show n - 3 < n by omega),
        if_pos (show n - 4 < n by omega), IH (n - 1) (by omega),
        IH (n - 3) (by omega), IH (n - 4) (by omega)]
      have hkey : (5 * ((n - 1) / 3) + 2 + (n - 1) % 3) +
          (5 * ((n - 3) / 3) + 2 + (n - 3) % 3) =
          (5 * ((n - 4) / 3) + 2 + (n - 4) % 3) +
          (5 * (n / 3) + 2 + n % 3) := by omega
      have hkeyZ : ((5 * ((n - 1) / 3) + 2 + (n - 1) % 3 : ℕ) : ℤ) +
          ((5 * ((n - 3) / 3) + 2 + (n - 3) % 3 : ℕ) : ℤ) =
          ((5 * ((n - 4) / 3) + 2 + (n - 4) % 3 : ℕ) : ℤ) +
          ((5 * (n / 3) + 2 + n % 3 : ℕ) : ℤ) := by exact_mod_cast hkey
      omega
  have hf1 : ∀ j, P11992531682766449510.f1 j = j ^ 2 := by
    intro j
    simp only [P11992531682766449510.f1, SequenceMachineLib.memo_apply]
  have hf2 : ∀ j, P11992531682766449510.f2 j = Nat.lcm 5 (j ^ 2 - j) := by
    intro j
    have haux : ∀ k : ℕ, k ≤ k ^ 2 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have he : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
        omega
    have hjle : j ≤ j ^ 2 := haux j
    have hnat : ((j : ℤ) - (j ^ 2 : ℤ)).natAbs = j ^ 2 - j := by
      have he : (j : ℤ) - (j ^ 2 : ℤ) = -(((j ^ 2 - j : ℕ)) : ℤ) := by
        rw [Nat.cast_sub hjle]
        push_cast
        ring
      rw [he]
      simp
    simp only [P11992531682766449510.f2, SequenceMachineLib.memo_apply]
    unfold Int.lcm
    have h5 : (5 : ℤ).natAbs = 5 := by norm_num
    rw [h5, hnat]
  have hp_iff : ∀ j, (P11992531682766449510.f1 j < P11992531682766449510.f2 j) ↔
      j % 5 = 2 ∨ j % 5 = 3 ∨ j % 5 = 4 := by
    intro j
    have hdvd_iff : (5 ∣ j ^ 2 - j) ↔ j % 5 = 0 ∨ j % 5 = 1 := by
      have hr : j % 5 = 0 ∨ j % 5 = 1 ∨ j % 5 = 2 ∨ j % 5 = 3 ∨ j % 5 = 4 := by
        have hlt : j % 5 < 5 := Nat.mod_lt j (by norm_num)
        omega
      set q := j / 5 with hqdef
      have hjq : j = 5 * q + j % 5 := by omega
      rcases hr with h | h | h | h | h
      · have hexp : j ^ 2 = 25 * q ^ 2 := by rw [hjq, h]; ring
        have ht : j ^ 2 - j = 25 * q ^ 2 - 5 * q := by omega
        have hdvd : 5 ∣ j ^ 2 - j := by
          rw [ht]
          use 5 * q ^ 2 - q
          omega
        simp [hdvd, h]
      · have hexp : j ^ 2 = 25 * q ^ 2 + 10 * q + 1 := by rw [hjq, h]; ring
        have ht : j ^ 2 - j = 25 * q ^ 2 + 5 * q := by omega
        have hdvd : 5 ∣ j ^ 2 - j := by
          rw [ht]
          use 5 * q ^ 2 + q
          ring
        simp [hdvd, h]
      · have hexp : j ^ 2 = 25 * q ^ 2 + 20 * q + 4 := by rw [hjq, h]; ring
        have ht : j ^ 2 - j = 25 * q ^ 2 + 15 * q + 2 := by omega
        have hndvd : ¬ 5 ∣ j ^ 2 - j := by
          rw [ht]
          intro hd
          omega
        simp [hndvd, h]
      · have hexp : j ^ 2 = 25 * q ^ 2 + 30 * q + 9 := by rw [hjq, h]; ring
        have ht : j ^ 2 - j = 25 * q ^ 2 + 25 * q + 6 := by omega
        have hndvd : ¬ 5 ∣ j ^ 2 - j := by
          rw [ht]
          intro hd
          omega
        simp [hndvd, h]
      · have hexp : j ^ 2 = 25 * q ^ 2 + 40 * q + 16 := by rw [hjq, h]; ring
        have ht : j ^ 2 - j = 25 * q ^ 2 + 35 * q + 12 := by omega
        have hndvd : ¬ 5 ∣ j ^ 2 - j := by
          rw [ht]
          intro hd
          omega
        simp [hndvd, h]
    rw [hf1 j, hf2 j]
    by_cases hdvd : 5 ∣ j ^ 2 - j
    · have hlcm : Nat.lcm 5 (j ^ 2 - j) = j ^ 2 - j :=
        Nat.dvd_antisymm (Nat.lcm_dvd hdvd (dvd_refl _)) (Nat.dvd_lcm_right 5 _)
      rw [hlcm]
      constructor
      · intro hlt
        exfalso
        omega
      · intro hdisj
        have hor := hdvd_iff.mp hdvd
        omega
    · have hgcd : Nat.gcd 5 (j ^ 2 - j) = 1 := by
        have hprime : Nat.Prime 5 := by norm_num
        have hgcdvd : Nat.gcd 5 (j ^ 2 - j) ∣ 5 := Nat.gcd_dvd_left 5 _
        rcases Nat.Prime.eq_one_or_self_of_dvd hprime _ hgcdvd with h | h
        · exact h
        · exfalso
          have hdvd5 : 5 ∣ j ^ 2 - j := by
            rw [← h]
            exact Nat.gcd_dvd_right 5 _
          exact hdvd hdvd5
      have hlcm : Nat.lcm 5 (j ^ 2 - j) = 5 * (j ^ 2 - j) := by
        simp [Nat.lcm, hgcd]
      rw [hlcm]
      constructor
      · intro hlt
        have hnot : ¬ (j % 5 = 0 ∨ j % 5 = 1) := fun h => hdvd (hdvd_iff.mpr h)
        have hlt5 : j % 5 < 5 := Nat.mod_lt j (by norm_num)
        omega
      · intro hdisj
        have hj2 : 2 ≤ j := by
          have hlt5 : j % 5 < 5 := Nat.mod_lt j (by norm_num)
          omega
        obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
        have he1 : (k + 2) ^ 2 = k ^ 2 + 4 * k + 4 := by ring
        have he2 : (k + 2) ^ 2 - (k + 2) = k ^ 2 + 3 * k + 2 := by
          rw [he1]
          omega
        rw [he2, he1]
        omega
  have hcount : ∀ m, Nat.count
      (fun j => P11992531682766449510.f1 j < P11992531682766449510.f2 j) m =
      3 * (m / 5) + ((m % 5) - 2) := by
    intro m
    induction m with
    | zero => simp
    | succ m IH =>
      rw [Nat.count_succ, IH]
      by_cases hm : m % 5 = 2 ∨ m % 5 = 3 ∨ m % 5 = 4
      · have hpm : (fun j => P11992531682766449510.f1 j <
            P11992531682766449510.f2 j) m := (hp_iff m).mpr hm
        rw [if_pos hpm]
        omega
      · have hpm : ¬ (fun j => P11992531682766449510.f1 j <
            P11992531682766449510.f2 j) m := by
          intro h
          exact hm ((hp_iff m).mp h)
        rw [if_neg hpm]
        omega
  have hpC : (fun j => P11992531682766449510.f1 j < P11992531682766449510.f2 j)
      (5 * (n / 3) + 2 + n % 3) :=
    (hp_iff _).mpr (by omega)
  have hcountC : Nat.count
      (fun j => P11992531682766449510.f1 j < P11992531682766449510.f2 j)
      (5 * (n / 3) + 2 + n % 3) = n := by
    rw [hcount]
    omega
  have hnth : Nat.nth
      (fun j => P11992531682766449510.f1 j < P11992531682766449510.f2 j) n =
      5 * (n / 3) + 2 + n % 3 := by
    have h := Nat.nth_count (p := fun j =>
      P11992531682766449510.f1 j < P11992531682766449510.f2 j) hpC
    rw [hcountC] at h
    exact h
  have ha_eq : P11992531682766449510.a n =
      Nat.nth (fun j => P11992531682766449510.f1 j < P11992531682766449510.f2 j) n := by
    simp only [P11992531682766449510.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
  rw [ha_eq, hnth]
  simp only [A047202, Nat.add_sub_cancel, hb n]
