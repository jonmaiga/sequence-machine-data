import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `fp[lcm(2, n+1)-1]+n` -/
theorem A047250.P15133864159555429363.correct : A047250.P15133864159555429363.Spec := by
  intro n
  have hgcd_one_of_odd : ∀ m : ℕ, Odd m → Nat.gcd 2 m = 1 := by
    intro m hm
    obtain ⟨k, hk⟩ := hm
    have hpos : 0 < Nat.gcd 2 m := by
      apply Nat.gcd_pos_of_pos_left
      norm_num
    have hdvd_right := Nat.gcd_dvd_right 2 m
    have hdvd_left := Nat.gcd_dvd_left 2 m
    have hle : Nat.gcd 2 m ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd_left
    have hcase : Nat.gcd 2 m = 1 ∨ Nat.gcd 2 m = 2 := by omega
    rcases hcase with h | h
    · exact h
    · rw [h] at hdvd_right
      obtain ⟨b, hb⟩ := hdvd_right
      omega
  have hlcm_odd : ∀ m : ℕ, Odd m → Nat.lcm 2 m = 2 * m := by
    intro m hm
    have hmul := Nat.gcd_mul_lcm 2 m
    rw [hgcd_one_of_odd m hm] at hmul
    simpa using hmul
  have hlcm_even_succ : ∀ j : ℕ, Odd j → Nat.lcm 2 (j + 1) = j + 1 := by
    intro j hj
    have hm_dvd : 2 ∣ j + 1 := by
      obtain ⟨k, hk⟩ := hj
      exact ⟨k + 1, by omega⟩
    have hgcd : Nat.gcd 2 (j + 1) = 2 := by
      apply le_antisymm
      · exact Nat.le_of_dvd (by norm_num) (Nat.gcd_dvd_left 2 (j + 1))
      · have hpos : 0 < Nat.gcd 2 (j + 1) := by
          apply Nat.gcd_pos_of_pos_left
          norm_num
        exact Nat.le_of_dvd hpos (Nat.dvd_gcd (dvd_refl 2) hm_dvd)
    have hmul := Nat.gcd_mul_lcm 2 (j + 1)
    rw [hgcd] at hmul
    omega
  have hf_even : ∀ j : ℕ, Even j → P15133864159555429363.f1 j = 2 * (j : ℤ) + 1 := by
    intro j hj
    have hodd : Odd (j + 1) := by
      obtain ⟨k, hk⟩ := hj
      exact ⟨k, by omega⟩
    show (Nat.lcm 2 (j + 1) : ℤ) - 1 = 2 * (j : ℤ) + 1
    rw [hlcm_odd (j + 1) hodd]
    push_cast
    ring
  have hf_odd : ∀ j : ℕ, Odd j → P15133864159555429363.f1 j = (j : ℤ) := by
    intro j hj
    show (Nat.lcm 2 (j + 1) : ℤ) - 1 = (j : ℤ)
    rw [hlcm_even_succ j hj]
    push_cast
    ring
  have hb0 : A047250.P17730186097441094621.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 3, 4, 5] : List ℕ)
      (fun n a => a (n - 4) + 6) (n := 0) (by decide)
    show SequenceMachineLib.rec ([0, 3, 4, 5] : List ℕ)
        (fun n a => a (n - 4) + 6) 0 = 0
    simpa using h
  have hb1 : A047250.P17730186097441094621.a 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 3, 4, 5] : List ℕ)
      (fun n a => a (n - 4) + 6) (n := 1) (by decide)
    show SequenceMachineLib.rec ([0, 3, 4, 5] : List ℕ)
        (fun n a => a (n - 4) + 6) 1 = 3
    simpa using h
  have hb2 : A047250.P17730186097441094621.a 2 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 3, 4, 5] : List ℕ)
      (fun n a => a (n - 4) + 6) (n := 2) (by decide)
    show SequenceMachineLib.rec ([0, 3, 4, 5] : List ℕ)
        (fun n a => a (n - 4) + 6) 2 = 4
    simpa using h
  have hb3 : A047250.P17730186097441094621.a 3 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 3, 4, 5] : List ℕ)
      (fun n a => a (n - 4) + 6) (n := 3) (by decide)
    show SequenceMachineLib.rec ([0, 3, 4, 5] : List ℕ)
        (fun n a => a (n - 4) + 6) 3 = 5
    simpa using h
  have hb_step : ∀ m : ℕ,
      A047250.P17730186097441094621.a (m + 4) =
        A047250.P17730186097441094621.a m + 6 := by
    intro m
    have hlen : ([0, 3, 4, 5] : List ℕ).length ≤ m + 4 := by
      have h4 : ([0, 3, 4, 5] : List ℕ).length = 4 := rfl
      omega
    have h := SequenceMachineLib.rec_of_le ([0, 3, 4, 5] : List ℕ)
      (fun n a => a (n - 4) + 6) hlen
    have hm4 : m + 4 - 4 = m := by omega
    show SequenceMachineLib.rec ([0, 3, 4, 5] : List ℕ)
        (fun n a => a (n - 4) + 6) (m + 4) =
      SequenceMachineLib.rec ([0, 3, 4, 5] : List ℕ)
        (fun n a => a (n - 4) + 6) m + 6
    rw [h]
    dsimp only []
    rw [hm4, if_pos (show m < m + 4 by omega)]
  have hb_formula : ∀ n : ℕ,
      A047250.P17730186097441094621.a n =
        6 * (n / 4) +
          (if n % 4 = 0 then 0 else if n % 4 = 1 then 3
           else if n % 4 = 2 then 4 else 5) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n < 4
      · interval_cases n <;> norm_num [hb0, hb1, hb2, hb3]
      · have hstepn :
            A047250.P17730186097441094621.a n =
              A047250.P17730186097441094621.a (n - 4) + 6 := by
          have h := hb_step (n - 4)
          rwa [show n - 4 + 4 = n by omega] at h
        rw [hstepn, ih (n - 4) (by omega)]
        have hmod : (n - 4) % 4 = n % 4 := by omega
        have hdiv : (n - 4) / 4 + 1 = n / 4 := by omega
        rw [hmod, ← hdiv]
        ring
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have hp0 : (fun j => ((0 : ℕ) : ℤ) < P15133864159555429363.f1 j) 0 := by
      show ((0 : ℕ) : ℤ) < P15133864159555429363.f1 0
      rw [hf_even 0 ⟨0, by ring⟩]
      norm_num
    have hnth0 :
        Nat.nth (fun j => ((0 : ℕ) : ℤ) < P15133864159555429363.f1 j) 0 = 0 := by
      have h := Nat.nth_count (p := fun j => ((0 : ℕ) : ℤ) < P15133864159555429363.f1 j) hp0
      simpa using h
    have ha0 : P15133864159555429363.a 0 = 0 := by
      show SequenceMachineLib.nth
          (fun j => ((0 : ℕ) : ℤ) < P15133864159555429363.f1 j) 0 + 0 = 0
      rw [SequenceMachineLib.nth_eq, hnth0]
    show ((P15133864159555429363.a 0 : ℕ) : ℤ) =
      ((A047250.P17730186097441094621.a 0 : ℕ) : ℤ)
    rw [ha0, hb0]
  · set t := (n - 1) / 4 with ht_def
    have hge : 4 * t + 1 ≤ n := by omega
    have hlt : n ≤ 4 * t + 4 := by omega
    have hp0 : (fun j => (n : ℤ) < P15133864159555429363.f1 j) (2 * t + 2) := by
      show (n : ℤ) < P15133864159555429363.f1 (2 * t + 2)
      rw [hf_even (2 * t + 2) ⟨t + 1, by ring⟩]
      omega
    have hcount :
        Nat.count (fun j => (n : ℤ) < P15133864159555429363.f1 j) (2 * t + 2) = 0 := by
      rw [Nat.count_eq_card_filter_range]
      have hfilt :
          Finset.filter (fun j => (n : ℤ) < P15133864159555429363.f1 j)
            (Finset.range (2 * t + 2)) = ∅ := by
        ext j
        constructor
        · intro hj
          rw [Finset.mem_filter, Finset.mem_range] at hj
          obtain ⟨hjlt, hjp⟩ := hj
          have hle : P15133864159555429363.f1 j ≤ (n : ℤ) := by
            rcases Nat.even_or_odd j with hev | hod
            · rw [hf_even j hev]
              obtain ⟨k, hk⟩ := hev
              omega
            · rw [hf_odd j hod]
              obtain ⟨k, hk⟩ := hod
              omega
          exact absurd hjp (not_lt.mpr hle)
        · intro hj
          simp at hj
      rw [hfilt]
      simp
    have hnth :
        Nat.nth (fun j => (n : ℤ) < P15133864159555429363.f1 j) 0 =
          2 * t + 2 := by
      have h := Nat.nth_count (p := fun j => (n : ℤ) < P15133864159555429363.f1 j) hp0
      rwa [hcount] at h
    have ha_eq : P15133864159555429363.a n = 2 * t + 2 + n := by
      show SequenceMachineLib.nth
          (fun j => (n : ℤ) < P15133864159555429363.f1 j) 0 + n =
        2 * t + 2 + n
      rw [SequenceMachineLib.nth_eq, hnth]
    have hnat :
        P15133864159555429363.a n =
          A047250.P17730186097441094621.a n := by
      rw [ha_eq, hb_formula n]
      have hcases : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
      rcases hcases with h | h | h | h <;> simp [h] <;> omega
    show ((P15133864159555429363.a n : ℕ) : ℤ) =
      ((A047250.P17730186097441094621.a n : ℕ) : ℤ)
    rw [hnat]
