import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `ceil(record[lcm(2, n)]/6)+n` -/
theorem A047222.P8641546075615688772.correct : A047222.P8641546075615688772.Spec := by
  have hf1 : ∀ j, P8641546075615688772.f1 j = Nat.lcm 2 j := by
    intro j
    simp only [P8641546075615688772.f1, SequenceMachineLib.memo_apply]
  have hrep : ∀ x : ℕ, ∃ m, x = 2 * m ∨ x = 2 * m + 1 := by
    intro x
    refine ⟨x / 2, ?_⟩
    omega
  have hgcd_odd : ∀ m, Nat.gcd 2 (2 * m + 1) = 1 := by
    intro m
    have h1 : Nat.gcd 2 (2 * m + 1) ∣ 2 := Nat.gcd_dvd_left 2 (2 * m + 1)
    have h2 : Nat.gcd 2 (2 * m + 1) ∣ 2 * m + 1 := Nat.gcd_dvd_right 2 (2 * m + 1)
    have hle : Nat.gcd 2 (2 * m + 1) ≤ 2 := Nat.le_of_dvd (by norm_num) h1
    have hcases : Nat.gcd 2 (2 * m + 1) = 0 ∨ Nat.gcd 2 (2 * m + 1) = 1 ∨ Nat.gcd 2 (2 * m + 1) = 2 := by omega
    rcases hcases with h | h | h
    · exfalso
      rw [h] at h1
      omega
    · exact h
    · exfalso
      rw [h] at h2
      omega
  have hf1_even : ∀ m, P8641546075615688772.f1 (2 * m) = 2 * m := by
    intro m
    rw [hf1 (2 * m)]
    apply Nat.dvd_antisymm
    · apply Nat.lcm_dvd
      · exact ⟨m, by ring⟩
      · exact dvd_refl _
    · exact Nat.dvd_lcm_right 2 (2 * m)
  have hf1_odd : ∀ m, P8641546075615688772.f1 (2 * m + 1) = 4 * m + 2 := by
    intro m
    have hgl := Nat.gcd_mul_lcm 2 (2 * m + 1)
    rw [hgcd_odd m] at hgl
    rw [hf1 (2 * m + 1)]
    omega
  have hrec_iff : ∀ j, (∀ l < j, P8641546075615688772.f1 l < P8641546075615688772.f1 j) ↔ (j = 0 ∨ j % 2 = 1) := by
    intro j
    obtain ⟨m, hm | hm⟩ := hrep j
    · subst hm
      by_cases hm0 : m = 0
      · subst hm0
        simp
      · constructor
        · intro hrec
          exfalso
          have hlt := hrec (2 * m - 1) (by omega)
          have e1 : 2 * m - 1 = 2 * (m - 1) + 1 := by omega
          rw [e1, hf1_odd (m - 1), hf1_even m] at hlt
          omega
        · intro hbad
          exfalso
          omega
    · subst hm
      constructor
      · intro _
        right
        omega
      · intro _ l hl
        obtain ⟨k, hk | hk⟩ := hrep l
        · subst hk
          rw [hf1_even k, hf1_odd m]
          omega
        · subst hk
          rw [hf1_odd k, hf1_odd m]
          omega
  have hcount : ∀ m, Nat.count (fun j => j = 0 ∨ j % 2 = 1) m = if m = 0 then 0 else m / 2 + 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      split_ifs with h1 h2 h3 <;> omega
  have hp0 : (fun j => j = 0 ∨ j % 2 = 1) 0 := Or.inl rfl
  have hnth0 : Nat.nth (fun j => j = 0 ∨ j % 2 = 1) 0 = 0 := by
    have h1 : Nat.nth (fun j => j = 0 ∨ j % 2 = 1) (Nat.count (fun j => j = 0 ∨ j % 2 = 1) 0) = 0 := by
      first
        | apply Nat.nth_count <;> assumption
        | apply Nat.nth_count_of_infinite <;> assumption
        | apply Nat.nth_count_of_forall_exists <;> assumption
    simpa using h1
  have hnth_succ : ∀ k, Nat.nth (fun j => j = 0 ∨ j % 2 = 1) (k + 1) = 2 * k + 1 := by
    intro k
    have hp : (fun j => j = 0 ∨ j % 2 = 1) (2 * k + 1) := Or.inr (by omega)
    have hcb : Nat.count (fun j => j = 0 ∨ j % 2 = 1) (2 * k + 1) = k + 1 := by
      rw [hcount, if_neg (show ¬ (2 * k + 1 = 0) by omega)]
      omega
    have h1 : Nat.nth (fun j => j = 0 ∨ j % 2 = 1) (Nat.count (fun j => j = 0 ∨ j % 2 = 1) (2 * k + 1)) = 2 * k + 1 := by
      first
        | apply Nat.nth_count <;> assumption
        | apply Nat.nth_count_of_infinite <;> assumption
        | apply Nat.nth_count_of_forall_exists <;> assumption
    rw [hcb] at h1
    exact h1
  have hfun : (fun j => ∀ l < j, P8641546075615688772.f1 l < P8641546075615688772.f1 j) = (fun j => j = 0 ∨ j % 2 = 1) := by
    funext j
    exact propext (hrec_iff j)
  have ha_zero : P8641546075615688772.a 0 = 0 := by
    have hf0 : P8641546075615688772.f1 0 = 0 := by
      rw [hf1 0]
      simp
    simp only [P8641546075615688772.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq, hfun, hnth0, hf0]
    simp
  have ha_succ : ∀ k, P8641546075615688772.a (k + 1) = ⌈(((4 * k + 2 : ℕ) : ℚ) / 6)⌉ + ((k + 1 : ℕ) : ℤ) := by
    intro k
    simp only [P8641546075615688772.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq, hfun, hnth_succ, hf1_odd]
  have hceil_eq : ∀ (x : ℚ) (z : ℤ), (z : ℚ) - 1 < x → x ≤ (z : ℚ) → ⌈x⌉ = z := by
    intro x z h1 h2
    exact Int.ceil_eq_iff.mpr ⟨h1, h2⟩
  have ha_3t : ∀ t, P8641546075615688772.a (3 * t) = 5 * (t : ℤ) := by
    intro t
    cases t with
    | zero => simpa using ha_zero
    | succ s =>
      have hceil : ⌈(((4 * (3 * s + 2) + 2 : ℕ) : ℚ) / 6)⌉ = 2 * (s : ℤ) + 2 := by
        apply hceil_eq
        · have hs : (0 : ℚ) ≤ (s : ℚ) := by positivity
          push_cast
          linarith
        · have hs : (0 : ℚ) ≤ (s : ℚ) := by positivity
          push_cast
          linarith
      rw [show 3 * (s + 1) = (3 * s + 2) + 1 by ring, ha_succ (3 * s + 2), hceil]
      push_cast
      ring
  have ha_3t1 : ∀ t, P8641546075615688772.a (3 * t + 1) = 5 * (t : ℤ) + 2 := by
    intro t
    have hceil : ⌈(((4 * (3 * t) + 2 : ℕ) : ℚ) / 6)⌉ = 2 * (t : ℤ) + 1 := by
      apply hceil_eq
      · have ht : (0 : ℚ) ≤ (t : ℚ) := by positivity
        push_cast
        linarith
      · have ht : (0 : ℚ) ≤ (t : ℚ) := by positivity
        push_cast
        linarith
    rw [ha_succ (3 * t), hceil]
    push_cast
    ring
  have ha_3t2 : ∀ t, P8641546075615688772.a (3 * t + 2) = 5 * (t : ℤ) + 3 := by
    intro t
    have hceil : ⌈(((4 * (3 * t + 1) + 2 : ℕ) : ℚ) / 6)⌉ = 2 * (t : ℤ) + 1 := by
      apply hceil_eq
      · have ht : (0 : ℚ) ≤ (t : ℚ) := by positivity
        push_cast
        linarith
      · have ht : (0 : ℚ) ≤ (t : ℚ) := by positivity
        push_cast
        linarith
    rw [show 3 * t + 2 = (3 * t + 1) + 1 by ring, ha_succ (3 * t + 1), hceil]
    push_cast
    ring
  have hb0 : A047222.P6769316524413247814.a 0 = 0 := by
    exact SequenceMachineLib.rec_of_lt ([0, 2, 3, 5] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by norm_num)
  have hb1 : A047222.P6769316524413247814.a 1 = 2 := by
    exact SequenceMachineLib.rec_of_lt ([0, 2, 3, 5] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by norm_num)
  have hb2 : A047222.P6769316524413247814.a 2 = 3 := by
    exact SequenceMachineLib.rec_of_lt ([0, 2, 3, 5] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by norm_num)
  have hb3 : A047222.P6769316524413247814.a 3 = 5 := by
    exact SequenceMachineLib.rec_of_lt ([0, 2, 3, 5] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by norm_num)
  have hb_step : ∀ n, 4 ≤ n → A047222.P6769316524413247814.a n = A047222.P6769316524413247814.a (n - 1) + A047222.P6769316524413247814.a (n - 3) - A047222.P6769316524413247814.a (n - 4) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le ([0, 2, 3, 5] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := n) (by simpa using hn)
    dsimp only at h
    rw [if_pos (show n - 1 < n by omega), if_pos (show n - 3 < n by omega), if_pos (show n - 4 < n by omega)] at h
    exact h
  have hmain : ∀ n, P8641546075615688772.a n = A047222.P6769316524413247814.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hnlt : n < 4
      · have hnc : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
        rcases hnc with rfl | rfl | rfl | rfl
        · rw [ha_zero, hb0]
        · have h := ha_3t1 0
          simp at h
          rw [h, hb1]
        · have h := ha_3t2 0
          simp at h
          rw [h, hb2]
        · have h := ha_3t 1
          simp at h
          rw [h, hb3]
      · have hn4 : 4 ≤ n := by omega
        rw [hb_step n hn4, ← ih (n - 1) (by omega), ← ih (n - 3) (by omega), ← ih (n - 4) (by omega)]
        have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
        rcases hmod with h0 | h0 | h0
        · obtain ⟨t, ht⟩ : ∃ t, n = 3 * t := ⟨n / 3, by omega⟩
          subst ht
          rw [ha_3t t, show 3 * t - 1 = 3 * (t - 1) + 2 by omega, ha_3t2 (t - 1), show 3 * t - 3 = 3 * (t - 1) by omega, ha_3t (t - 1), show 3 * t - 4 = 3 * (t - 2) + 2 by omega, ha_3t2 (t - 2)]
          have e1 : ((t - 1 : ℕ) : ℤ) = (t : ℤ) - 1 := by omega
          have e2 : ((t - 2 : ℕ) : ℤ) = (t : ℤ) - 2 := by omega
          rw [e1, e2]
          push_cast
          ring
        · obtain ⟨t, ht⟩ : ∃ t, n = 3 * t + 1 := ⟨n / 3, by omega⟩
          subst ht
          rw [ha_3t1 t, show 3 * t + 1 - 1 = 3 * t by omega, ha_3t t, show 3 * t + 1 - 3 = 3 * (t - 1) + 1 by omega, ha_3t1 (t - 1), show 3 * t + 1 - 4 = 3 * (t - 1) by omega, ha_3t (t - 1)]
          have e1 : ((t - 1 : ℕ) : ℤ) = (t : ℤ) - 1 := by omega
          rw [e1]
          push_cast
          ring
        · obtain ⟨t, ht⟩ : ∃ t, n = 3 * t + 2 := ⟨n / 3, by omega⟩
          subst ht
          rw [ha_3t2 t, show 3 * t + 2 - 1 = 3 * t + 1 by omega, ha_3t1 t, show 3 * t + 2 - 3 = 3 * (t - 1) + 2 by omega, ha_3t2 (t - 1), show 3 * t + 2 - 4 = 3 * (t - 1) + 1 by omega, ha_3t1 (t - 1)]
          have e1 : ((t - 1 : ℕ) : ℤ) = (t : ℤ) - 1 := by omega
          rw [e1]
          push_cast
          ring
  intro n
  have hA : A047222 (n + 1) = A047222.P6769316524413247814.a n := by
    simp [A047222]
  rw [hA]
  exact hmain n
