import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `record[2*n/and(4, n²)!]` -/
theorem A047395.P14004744831376644898.correct : A047395.P14004744831376644898.Spec := by
  have htest_mod8 : ∀ m : ℕ, Nat.testBit m 2 = Nat.testBit (m % 8) 2 := by
    intro m
    have h : Nat.testBit (m % 8) 2 = Nat.testBit m 2 := by
      have e : (8 : ℕ) = 2 ^ 3 := by norm_num
      rw [e, Nat.testBit_mod_two_pow]
      simp
    exact h.symm
  have hbit2 : ∀ n : ℕ, Nat.testBit (n ^ 2) 2 = decide (n % 4 = 2) := by
    intro n
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ n = 4 * q + r :=
      ⟨n / 4, n % 4, Nat.mod_lt _ (by norm_num), by omega⟩
    interval_cases r
    · have hm : (4 * q + 0) ^ 2 % 8 = 0 := by
        have e : (4 * q + 0) ^ 2 = 8 * (2 * q ^ 2) := by ring
        rw [e]
        omega
      have hmod : (4 * q + 0) % 4 = 0 := by omega
      rw [htest_mod8, hm, hmod]
      decide
    · have hm : (4 * q + 1) ^ 2 % 8 = 1 := by
        have e : (4 * q + 1) ^ 2 = 8 * (2 * q ^ 2 + q) + 1 := by ring
        rw [e]
        omega
      have hmod : (4 * q + 1) % 4 = 1 := by omega
      rw [htest_mod8, hm, hmod]
      decide
    · have hm : (4 * q + 2) ^ 2 % 8 = 4 := by
        have e : (4 * q + 2) ^ 2 = 8 * (2 * q ^ 2 + 2 * q) + 4 := by ring
        rw [e]
        omega
      have hmod : (4 * q + 2) % 4 = 2 := by omega
      rw [htest_mod8, hm, hmod]
      decide
    · have hm : (4 * q + 3) ^ 2 % 8 = 1 := by
        have e : (4 * q + 3) ^ 2 = 8 * (2 * q ^ 2 + 3 * q + 1) + 1 := by ring
        rw [e]
        omega
      have hmod : (4 * q + 3) % 4 = 3 := by omega
      rw [htest_mod8, hm, hmod]
      decide
  have htest4 : ∀ i : ℕ, Nat.testBit 4 i = decide (i = 2) := by
    intro i
    by_cases hi : i = 2
    · subst hi
      decide
    · by_cases hlt : i < 2
      · interval_cases i
        · decide
        · decide
      · have hi3 : 3 ≤ i := by omega
        have hle : (2 : ℕ) ^ 3 ≤ 2 ^ i := by gcongr <;> omega
        have hltpow : 4 < 2 ^ i := by
          calc (4 : ℕ) < 2 ^ 3 := by norm_num
            _ ≤ 2 ^ i := hle
        have e : Nat.testBit 4 i = Nat.testBit (4 % 2 ^ i) i := by
          rw [Nat.mod_eq_of_lt hltpow]
        rw [e, Nat.testBit_mod_two_pow]
        simp [hi]
  have hland : ∀ n : ℕ, Nat.land 4 (n ^ 2) = if n % 4 = 2 then 4 else 0 := by
    intro n
    apply Nat.eq_of_testBit_eq
    intro i
    have htb : Nat.testBit (Nat.land 4 (n ^ 2)) i = (Nat.testBit 4 i && Nat.testBit (n ^ 2) i) :=
      Nat.testBit_land 4 (n ^ 2) i
    rw [htb]
    by_cases hi : i = 2
    · subst hi
      by_cases hn : n % 4 = 2
      · simp [hn, htest4 2, hbit2 n]
      · simp [hn, htest4 2, hbit2 n]
    · by_cases hn : n % 4 = 2
      · simp [hn, hi, htest4 i]
      · simp [hn, hi, htest4 i]
  have hf_ne : ∀ n : ℕ, n % 4 ≠ 2 → P14004744831376644898.f1 n = 2 * (n : ℚ) := by
    intro n hn
    simp only [P14004744831376644898.f1, SequenceMachineLib.memo_apply]
    rw [hland n, if_neg hn]
    simp
  have hf_eq2 : ∀ n : ℕ, n % 4 = 2 → P14004744831376644898.f1 n = (n : ℚ) / 12 := by
    intro n hn
    simp only [P14004744831376644898.f1, SequenceMachineLib.memo_apply]
    rw [hland n, if_pos hn]
    have hfact : ((Nat.factorial 4 : ℕ) : ℚ) = 24 := by norm_num [Nat.factorial]
    rw [hfact]
    ring
  have hrec : ∀ j : ℕ, (∀ l < j, P14004744831376644898.f1 l < P14004744831376644898.f1 j)
      ↔ j % 4 ≠ 2 := by
    intro j
    constructor
    · intro hj hn2
      have hjge : 2 ≤ j := by omega
      have hlt := hj (j - 1) (by omega)
      have hprev : (j - 1) % 4 ≠ 2 := by omega
      rw [hf_ne (j - 1) hprev, hf_eq2 j hn2] at hlt
      have hcast : (((j - 1 : ℕ)) : ℚ) = (j : ℚ) - 1 := by
        rw [Nat.cast_sub (show 1 ≤ j by omega)]
        simp
      rw [hcast] at hlt
      have hjq : (2 : ℚ) ≤ (j : ℚ) := by exact_mod_cast hjge
      linarith
    · intro hj l hl
      rw [hf_ne j hj]
      have hcast : (l : ℚ) < (j : ℚ) := by exact_mod_cast hl
      by_cases hl2 : l % 4 = 2
      · rw [hf_eq2 l hl2]
        linarith
      · rw [hf_ne l hl2]
        linarith
  have hcount4 : ∀ k : ℕ, Nat.count
      (fun j => ∀ l < j, P14004744831376644898.f1 l < P14004744831376644898.f1 j) (4 * k) = 3 * k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hp0 : (fun j => ∀ l < j, P14004744831376644898.f1 l < P14004744831376644898.f1 j)
          (4 * k) := (hrec _).mpr (by omega)
      have hp1 : (fun j => ∀ l < j, P14004744831376644898.f1 l < P14004744831376644898.f1 j)
          (4 * k + 1) := (hrec _).mpr (by omega)
      have hp2 : ¬ (fun j => ∀ l < j, P14004744831376644898.f1 l < P14004744831376644898.f1 j)
          (4 * k + 1 + 1) := by
        intro h
        have hm := (hrec _).mp h
        omega
      have hp3 : (fun j => ∀ l < j, P14004744831376644898.f1 l < P14004744831376644898.f1 j)
          (4 * k + 1 + 1 + 1) := (hrec _).mpr (by omega)
      have e : 4 * (k + 1) = 4 * k + 1 + 1 + 1 + 1 := by ring
      rw [e]
      simp only [Nat.count_succ, ih, if_pos hp3, if_neg hp2, if_pos hp1, if_pos hp0] <;> omega
  have hcount1 : ∀ k : ℕ, Nat.count
      (fun j => ∀ l < j, P14004744831376644898.f1 l < P14004744831376644898.f1 j) (4 * k + 1) = 3 * k + 1 := by
    intro k
    have hp0 : (fun j => ∀ l < j, P14004744831376644898.f1 l < P14004744831376644898.f1 j)
        (4 * k) := (hrec _).mpr (by omega)
    rw [Nat.count_succ, hcount4 k, if_pos hp0]
  have hcount3 : ∀ k : ℕ, Nat.count
      (fun j => ∀ l < j, P14004744831376644898.f1 l < P14004744831376644898.f1 j) (4 * k + 3) = 3 * k + 2 := by
    intro k
    have hp1 : (fun j => ∀ l < j, P14004744831376644898.f1 l < P14004744831376644898.f1 j)
        (4 * k + 1) := (hrec _).mpr (by omega)
    have hp2 : ¬ (fun j => ∀ l < j, P14004744831376644898.f1 l < P14004744831376644898.f1 j)
        (4 * k + 1 + 1) := by
      intro h
      have hm := (hrec _).mp h
      omega
    have e : 4 * k + 3 = 4 * k + 1 + 1 + 1 := by ring
    rw [e, Nat.count_succ, Nat.count_succ, hcount1 k, if_neg hp2, if_pos hp1] <;> omega
  have hnth0 : ∀ k : ℕ, Nat.nth
      (fun j => ∀ l < j, P14004744831376644898.f1 l < P14004744831376644898.f1 j) (3 * k) = 4 * k := by
    intro k
    have hp : (fun j => ∀ l < j, P14004744831376644898.f1 l < P14004744831376644898.f1 j)
        (4 * k) := (hrec _).mpr (by omega)
    have h := Nat.nth_count
      (p := fun j => ∀ l < j, P14004744831376644898.f1 l < P14004744831376644898.f1 j) hp
    rw [hcount4 k] at h
    exact h
  have hnth1 : ∀ k : ℕ, Nat.nth
      (fun j => ∀ l < j, P14004744831376644898.f1 l < P14004744831376644898.f1 j) (3 * k + 1) = 4 * k + 1 := by
    intro k
    have hp : (fun j => ∀ l < j, P14004744831376644898.f1 l < P14004744831376644898.f1 j)
        (4 * k + 1) := (hrec _).mpr (by omega)
    have h := Nat.nth_count
      (p := fun j => ∀ l < j, P14004744831376644898.f1 l < P14004744831376644898.f1 j) hp
    rw [hcount1 k] at h
    exact h
  have hnth2 : ∀ k : ℕ, Nat.nth
      (fun j => ∀ l < j, P14004744831376644898.f1 l < P14004744831376644898.f1 j) (3 * k + 2) = 4 * k + 3 := by
    intro k
    have hp : (fun j => ∀ l < j, P14004744831376644898.f1 l < P14004744831376644898.f1 j)
        (4 * k + 3) := (hrec _).mpr (by omega)
    have h := Nat.nth_count
      (p := fun j => ∀ l < j, P14004744831376644898.f1 l < P14004744831376644898.f1 j) hp
    rw [hcount3 k] at h
    exact h
  have hb0 : A047395.P2627764212287270210.a 0 = 0 := by
    simp [A047395.P2627764212287270210.a, SequenceMachineLib.rec_of_lt]
  have hb1 : A047395.P2627764212287270210.a 1 = 2 := by
    simp [A047395.P2627764212287270210.a, SequenceMachineLib.rec_of_lt]
  have hb2 : A047395.P2627764212287270210.a 2 = 6 := by
    simp [A047395.P2627764212287270210.a, SequenceMachineLib.rec_of_lt]
  have hb3 : A047395.P2627764212287270210.a 3 = 8 := by
    simp [A047395.P2627764212287270210.a, SequenceMachineLib.rec_of_lt]
  have hb_rec : ∀ n : ℕ, 4 ≤ n → A047395.P2627764212287270210.a n
      = A047395.P2627764212287270210.a (n - 1) + A047395.P2627764212287270210.a (n - 3)
        - A047395.P2627764212287270210.a (n - 4) := by
    intro n hn
    have hlen : ([0, 2, 6, 8] : List ℤ).length ≤ n := by simpa using hn
    have h := SequenceMachineLib.rec_of_le ([0, 2, 6, 8] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) hlen
    simp only [A047395.P2627764212287270210.a]
    rw [h]
    simp only []
    rw [if_pos (show n - 1 < n by omega), if_pos (show n - 3 < n by omega),
      if_pos (show n - 4 < n by omega)]
  have hb : ∀ n : ℕ, A047395.P2627764212287270210.a n
      = if n % 3 = 0 then 8 * ((n / 3 : ℕ) : ℤ)
        else if n % 3 = 1 then 8 * ((n / 3 : ℕ) : ℤ) + 2
        else 8 * ((n / 3 : ℕ) : ℤ) + 6 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn4 : n < 4
      · interval_cases n
        · rw [hb0]; norm_num
        · rw [hb1]; norm_num
        · rw [hb2]; norm_num
        · rw [hb3]; norm_num
      · have hn4' : 4 ≤ n := by omega
        rw [hb_rec n hn4', ih (n - 1) (by omega), ih (n - 3) (by omega), ih (n - 4) (by omega)]
        by_cases hr0 : n % 3 = 0
        · have hc1 : (((n - 1) / 3 : ℕ) : ℤ) = ((n / 3 : ℕ) : ℤ) - 1 := by omega
          have hc3 : (((n - 3) / 3 : ℕ) : ℤ) = ((n / 3 : ℕ) : ℤ) - 1 := by omega
          have hc4 : (((n - 4) / 3 : ℕ) : ℤ) = ((n / 3 : ℕ) : ℤ) - 2 := by omega
          rw [if_pos hr0,
            if_neg (show ¬ (n - 1) % 3 = 0 by omega), if_neg (show ¬ (n - 1) % 3 = 1 by omega),
            if_pos (show (n - 3) % 3 = 0 by omega),
            if_neg (show ¬ (n - 4) % 3 = 0 by omega), if_neg (show ¬ (n - 4) % 3 = 1 by omega),
            hc1, hc3, hc4]
          ring
        · by_cases hr1 : n % 3 = 1
          · have hc1 : (((n - 1) / 3 : ℕ) : ℤ) = ((n / 3 : ℕ) : ℤ) := by omega
            have hc3 : (((n - 3) / 3 : ℕ) : ℤ) = ((n / 3 : ℕ) : ℤ) - 1 := by omega
            have hc4 : (((n - 4) / 3 : ℕ) : ℤ) = ((n / 3 : ℕ) : ℤ) - 1 := by omega
            rw [if_neg hr0, if_pos hr1,
              if_pos (show (n - 1) % 3 = 0 by omega),
              if_neg (show ¬ (n - 3) % 3 = 0 by omega), if_pos (show (n - 3) % 3 = 1 by omega),
              if_pos (show (n - 4) % 3 = 0 by omega),
              hc1, hc3, hc4]
            ring
          · have hc1 : (((n - 1) / 3 : ℕ) : ℤ) = ((n / 3 : ℕ) : ℤ) := by omega
            have hc3 : (((n - 3) / 3 : ℕ) : ℤ) = ((n / 3 : ℕ) : ℤ) - 1 := by omega
            have hc4 : (((n - 4) / 3 : ℕ) : ℤ) = ((n / 3 : ℕ) : ℤ) - 1 := by omega
            rw [if_neg hr0, if_neg hr1,
              if_neg (show ¬ (n - 1) % 3 = 0 by omega), if_pos (show (n - 1) % 3 = 1 by omega),
              if_neg (show ¬ (n - 3) % 3 = 0 by omega), if_neg (show ¬ (n - 3) % 3 = 1 by omega),
              if_neg (show ¬ (n - 4) % 3 = 0 by omega), if_pos (show (n - 4) % 3 = 1 by omega),
              hc1, hc3, hc4]
            ring
  intro n
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 3 ∧ n = 3 * k + r :=
    ⟨n / 3, n % 3, Nat.mod_lt _ (by norm_num), by omega⟩
  interval_cases r
  · simp only [add_zero]
    have haf : P14004744831376644898.a (3 * k) = P14004744831376644898.f1 (4 * k) := by
      simp only [P14004744831376644898.a, SequenceMachineLib.memo_apply,
        SequenceMachineLib.nth_eq, hnth0 k]
    rw [haf, hf_ne (4 * k) (by omega)]
    have hA : A047395 (3 * k + 1) = A047395.P2627764212287270210.a (3 * k) := by
      simp only [A047395, Nat.add_sub_cancel]
    rw [hA, hb (3 * k)]
    have hmod : (3 * k) % 3 = 0 := by omega
    have hdiv : (3 * k) / 3 = k := by omega
    rw [if_pos hmod, hdiv]
    push_cast
    ring
  · have haf : P14004744831376644898.a (3 * k + 1) = P14004744831376644898.f1 (4 * k + 1) := by
      simp only [P14004744831376644898.a, SequenceMachineLib.memo_apply,
        SequenceMachineLib.nth_eq, hnth1 k]
    rw [haf, hf_ne (4 * k + 1) (by omega)]
    have hA : A047395 (3 * k + 1 + 1) = A047395.P2627764212287270210.a (3 * k + 1) := by
      simp only [A047395, Nat.add_sub_cancel]
    rw [hA, hb (3 * k + 1)]
    have hmod0 : ¬ (3 * k + 1) % 3 = 0 := by omega
    have hmod1 : (3 * k + 1) % 3 = 1 := by omega
    have hdiv : (3 * k + 1) / 3 = k := by omega
    rw [if_neg hmod0, if_pos hmod1, hdiv]
    push_cast
    ring
  · have haf : P14004744831376644898.a (3 * k + 2) = P14004744831376644898.f1 (4 * k + 3) := by
      simp only [P14004744831376644898.a, SequenceMachineLib.memo_apply,
        SequenceMachineLib.nth_eq, hnth2 k]
    rw [haf, hf_ne (4 * k + 3) (by omega)]
    have hA : A047395 (3 * k + 2 + 1) = A047395.P2627764212287270210.a (3 * k + 2) := by
      simp only [A047395, Nat.add_sub_cancel]
    rw [hA, hb (3 * k + 2)]
    have hmod0 : ¬ (3 * k + 2) % 3 = 0 := by omega
    have hmod1 : ¬ (3 * k + 2) % 3 = 1 := by omega
    have hdiv : (3 * k + 2) / 3 = k := by omega
    rw [if_neg hmod0, if_neg hmod1, hdiv]
    push_cast
    ring
