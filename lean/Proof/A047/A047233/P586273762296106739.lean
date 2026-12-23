import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `fp[lcm(2, n+1)/6]` -/
theorem A047233.P586273762296106739.correct : A047233.P586273762296106739.Spec := by
  intro n
  have hodd_lcm : ∀ j : ℕ, Odd j → Nat.lcm 2 j = 2 * j := by
    intro j hjodd
    obtain ⟨k, hk⟩ := hjodd
    have hgcd : Nat.gcd 2 j = 1 := by
      have hpos : 0 < Nat.gcd 2 j := by
        apply Nat.gcd_pos_of_pos_left
        norm_num
      have hdvdj : Nat.gcd 2 j ∣ j := Nat.gcd_dvd_right 2 j
      have hdvd2 : Nat.gcd 2 j ∣ 2 := Nat.gcd_dvd_left 2 j
      have hle : Nat.gcd 2 j ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd2
      obtain ⟨a, ha⟩ := hdvd2
      obtain ⟨b, hb⟩ := hdvdj
      have hcase : Nat.gcd 2 j = 1 ∨ Nat.gcd 2 j = 2 := by omega
      rcases hcase with h | h
      · exact h
      · rw [h] at ha hb
        omega
    have hmul := Nat.gcd_mul_lcm 2 j
    rw [hgcd] at hmul
    simpa using hmul
  have heven_lcm : ∀ j : ℕ, Even j → Nat.lcm 2 j = j := by
    intro j hj
    obtain ⟨k, hk⟩ := hj
    have hgcd : Nat.gcd 2 j = 2 := by
      have hdvd2 : 2 ∣ Nat.gcd 2 j := by
        apply Nat.dvd_gcd
        · exact dvd_refl 2
        · exact ⟨k, by omega⟩
      have hdvdg : Nat.gcd 2 j ∣ 2 := Nat.gcd_dvd_left 2 j
      have hpos : 0 < Nat.gcd 2 j := by
        apply Nat.gcd_pos_of_pos_left
        norm_num
      have h2le : 2 ≤ Nat.gcd 2 j := by
        obtain ⟨g, hg⟩ := hdvd2
        omega
      have hle : Nat.gcd 2 j ≤ 2 := Nat.le_of_dvd (by norm_num) hdvdg
      omega
    have hmul := Nat.gcd_mul_lcm 2 j
    rw [hgcd] at hmul
    omega
  have hb : ∀ m : ℕ, A047233.P16963656262737619274.a m = ((3 * m + m % 2 : ℕ) : ℤ) := by
    intro m
    induction m with
    | zero =>
      have h0 : A047233.P16963656262737619274.a 0 = 0 := by
        show SequenceMachineLib.rec [(0 : ℤ)] (fun n a => (6 * (n + 1) : ℤ) - a (n - 1) - 8) 0 = 0
        rw [SequenceMachineLib.rec_of_lt [(0 : ℤ)] (fun n a => (6 * (n + 1) : ℤ) - a (n - 1) - 8) (by simp)]
        simp
      rw [h0]
      norm_num
    | succ m ih =>
      have hstep : A047233.P16963656262737619274.a (m + 1) =
          (6 * ((m + 1) + 1 : ℤ)) - A047233.P16963656262737619274.a m - 8 := by
        show SequenceMachineLib.rec [(0 : ℤ)] (fun n a => (6 * (n + 1) : ℤ) - a (n - 1) - 8) (m + 1) =
          (6 * ((m + 1) + 1 : ℤ)) -
            SequenceMachineLib.rec [(0 : ℤ)] (fun n a => (6 * (n + 1) : ℤ) - a (n - 1) - 8) m - 8
        rw [SequenceMachineLib.rec_of_le [(0 : ℤ)] (fun n a => (6 * (n + 1) : ℤ) - a (n - 1) - 8) (by simp)]
        simp
      rw [hstep, ih]
      rcases Nat.even_or_odd m with hm | hm
      · have hm2 : m % 2 = 0 := by
          obtain ⟨k, hk⟩ := hm
          omega
        have hm12 : (m + 1) % 2 = 1 := by omega
        rw [hm2, hm12]
        push_cast
        ring
      · have hm2 : m % 2 = 1 := by
          obtain ⟨k, hk⟩ := hm
          omega
        have hm12 : (m + 1) % 2 = 0 := by omega
        rw [hm2, hm12]
        push_cast
        ring
  have hodd_c : Odd (3 * n + n % 2 + 1) := by
    rcases Nat.even_or_odd n with hn | hn
    · obtain ⟨k, hk⟩ := hn
      exact ⟨3 * k, by omega⟩
    · obtain ⟨k, hk⟩ := hn
      exact ⟨3 * k + 2, by omega⟩
  have hnat0 : 6 * n < Nat.lcm 2 (3 * n + n % 2 + 1) := by
    rw [hodd_lcm _ hodd_c]
    omega
  have hp0 : (n : ℚ) < P586273762296106739.f1 (3 * n + n % 2) := by
    show (n : ℚ) < (Nat.lcm 2 (3 * n + n % 2 + 1) : ℚ) / 6
    have hq : ((6 * n : ℕ) : ℚ) < (Nat.lcm 2 (3 * n + n % 2 + 1) : ℚ) := by
      exact_mod_cast hnat0
    push_cast at hq
    linarith
  have hcount : Nat.count (fun j : ℕ => (n : ℚ) < P586273762296106739.f1 j)
      (3 * n + n % 2) = 0 := by
    rw [Nat.count_eq_card_filter_range]
    have hf : Finset.filter (fun j : ℕ => (n : ℚ) < P586273762296106739.f1 j)
        (Finset.range (3 * n + n % 2)) = ∅ := by
      ext j
      constructor
      · intro hj
        rw [Finset.mem_filter, Finset.mem_range] at hj
        obtain ⟨hjlt, hjp⟩ := hj
        have hnat : 6 * n < Nat.lcm 2 (j + 1) := by
          have hjp' : (n : ℚ) < (Nat.lcm 2 (j + 1) : ℚ) / 6 := hjp
          have hq6 : (6 : ℚ) * (n : ℚ) < (Nat.lcm 2 (j + 1) : ℚ) := by linarith
          exact_mod_cast hq6
        rcases Nat.even_or_odd (j + 1) with hev | hod
        · rw [heven_lcm _ hev] at hnat
          omega
        · rw [hodd_lcm _ hod] at hnat
          obtain ⟨t, ht⟩ := hod
          omega
      · intro hj
        simp at hj
    rw [hf]
    simp
  have hnth : Nat.nth (fun j : ℕ => (n : ℚ) < P586273762296106739.f1 j) 0 =
      3 * n + n % 2 := by
    have h := Nat.nth_count (p := fun j : ℕ => (n : ℚ) < P586273762296106739.f1 j) hp0
    rwa [hcount] at h
  have ha_eq : P586273762296106739.a n = 3 * n + n % 2 := by
    show SequenceMachineLib.nth (fun j : ℕ => (n : ℚ) < P586273762296106739.f1 j) 0 =
      3 * n + n % 2
    rw [SequenceMachineLib.nth_eq, hnth]
  have hRHS : A047233 (n + 1) = A047233.P16963656262737619274.a n := rfl
  rw [ha_eq, hRHS, hb n]
