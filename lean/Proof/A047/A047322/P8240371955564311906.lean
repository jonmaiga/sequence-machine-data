import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[gcd(n, floor(n²/(2*n+1)))²]` -/
theorem A047322.P8240371955564311906.correct : A047322.P8240371955564311906.Spec := by
  have hfloor_odd : ∀ m : ℕ, ⌊(((2 * m + 1 : ℕ) : ℚ) ^ 2) / (2 * (((2 * m + 1 : ℕ) : ℚ)) + 1)⌋ = (m : ℤ) := by
    intro m
    have hm : (0 : ℚ) ≤ (m : ℚ) := by positivity
    have hpos : (0 : ℚ) < 2 * (((2 * m + 1 : ℕ) : ℚ)) + 1 := by positivity
    rw [Int.floor_eq_iff]
    constructor
    · rw [le_div_iff₀ hpos]
      push_cast
      nlinarith [hm]
    · rw [div_lt_iff₀ hpos]
      push_cast
      nlinarith [hm]
  have hfloor_even : ∀ m : ℕ, 1 ≤ m → ⌊(((2 * m : ℕ) : ℚ) ^ 2) / (2 * (((2 * m : ℕ) : ℚ)) + 1)⌋ = (m : ℤ) - 1 := by
    intro m hm1nat
    have hm : (0 : ℚ) ≤ (m : ℚ) := by positivity
    have hm1 : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm1nat
    have hpos : (0 : ℚ) < 2 * (((2 * m : ℕ) : ℚ)) + 1 := by positivity
    rw [Int.floor_eq_iff]
    constructor
    · rw [le_div_iff₀ hpos]
      push_cast
      nlinarith [hm, hm1]
    · rw [div_lt_iff₀ hpos]
      push_cast
      nlinarith [hm, hm1]
  have hgcd_cast : ∀ a b : ℕ, Int.gcd (a : ℤ) (b : ℤ) = Nat.gcd a b := by
    intro a b
    simp
  have hgcd_one : ∀ a b : ℕ, (∀ d : ℕ, d ∣ a → d ∣ b → d ∣ 1) → Nat.gcd a b = 1 := by
    intro a b h
    exact Nat.dvd_one.mp (h _ (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b))
  have hdvd_sub : ∀ {d a b : ℕ}, d ∣ a → d ∣ b → b ≤ a → d ∣ a - b := by
    intro d a b ha hb hab
    apply Nat.dvd_sub <;> assumption
  have hf_mod0 : ∀ t : ℕ, 1 ≤ t → P8240371955564311906.f1 (4 * t) = 1 := by
    intro t ht
    have hn : 4 * t = 2 * (2 * t) := by ring
    rw [hn]
    simp only [P8240371955564311906.f1, SequenceMachineLib.memo_apply]
    have hfloor := hfloor_even (2 * t) (by omega)
    have hcast : (((2 * t : ℕ) : ℤ)) - 1 = (((2 * t - 1 : ℕ) : ℤ)) := by
      rw [Nat.cast_sub (by omega : (1 : ℕ) ≤ 2 * t)]
      simp
    rw [hcast] at hfloor
    have hg : Nat.gcd (2 * (2 * t)) (2 * t - 1) = 1 := by
      apply hgcd_one
      intro d hd1 hd2
      have hd2' : d ∣ 2 * (2 * t - 1) := dvd_mul_of_dvd_right hd2 2
      have hdvd2 : d ∣ 2 := by
        have h := hdvd_sub hd1 hd2' (by omega)
        have heq : 2 * (2 * t) - 2 * (2 * t - 1) = 2 := by omega
        rwa [heq] at h
      have hdeven : d ∣ 2 * (t - 1) := dvd_mul_of_dvd_left hdvd2 (t - 1)
      have h := hdvd_sub hd2 hdeven (by omega)
      have heq : (2 * t - 1) - 2 * (t - 1) = 1 := by omega
      rwa [heq] at h
    rw [hfloor, hgcd_cast, hg]
    norm_num
  have hf_mod1 : ∀ t : ℕ, P8240371955564311906.f1 (4 * t + 1) = 1 := by
    intro t
    have hn : 4 * t + 1 = 2 * (2 * t) + 1 := by ring
    rw [hn]
    simp only [P8240371955564311906.f1, SequenceMachineLib.memo_apply]
    have hg : Nat.gcd (2 * (2 * t) + 1) (2 * t) = 1 := by
      apply hgcd_one
      intro d hd1 hd2
      have hd3 : d ∣ (2 * t) * 2 := dvd_mul_of_dvd_left hd2 2
      have h := hdvd_sub hd1 hd3 (by omega)
      have heq : (2 * (2 * t) + 1) - (2 * t) * 2 = 1 := by omega
      rwa [heq] at h
    rw [hfloor_odd (2 * t), hgcd_cast, hg]
    norm_num
  have hf_mod2 : ∀ t : ℕ, P8240371955564311906.f1 (4 * t + 2) = 4 := by
    intro t
    have hn : 4 * t + 2 = 2 * (2 * t + 1) := by ring
    rw [hn]
    simp only [P8240371955564311906.f1, SequenceMachineLib.memo_apply]
    have hfloor := hfloor_even (2 * t + 1) (by omega)
    have hcast : (((2 * t + 1 : ℕ) : ℤ)) - 1 = ((((2 * t + 1) - 1 : ℕ) : ℤ)) := by
      rw [Nat.cast_sub (by omega : (1 : ℕ) ≤ 2 * t + 1)]
      simp
    rw [hcast] at hfloor
    have hg : Nat.gcd (2 * (2 * t + 1)) ((2 * t + 1) - 1) = 2 := by
      apply Nat.dvd_antisymm
      · have h1 := Nat.gcd_dvd_left (2 * (2 * t + 1)) ((2 * t + 1) - 1)
        have h2 := Nat.gcd_dvd_right (2 * (2 * t + 1)) ((2 * t + 1) - 1)
        have h3 : Nat.gcd (2 * (2 * t + 1)) ((2 * t + 1) - 1) ∣ ((2 * t + 1) - 1) * 2 := dvd_mul_of_dvd_left h2 2
        have h := hdvd_sub h1 h3 (by omega)
        have heq : 2 * (2 * t + 1) - ((2 * t + 1) - 1) * 2 = 2 := by omega
        rwa [heq] at h
      · apply Nat.dvd_gcd
        · exact ⟨2 * t + 1, by ring⟩
        · exact ⟨t, by omega⟩
    rw [hfloor, hgcd_cast, hg]
    norm_num
  have hf_mod3 : ∀ t : ℕ, P8240371955564311906.f1 (4 * t + 3) = 1 := by
    intro t
    have hn : 4 * t + 3 = 2 * (2 * t + 1) + 1 := by ring
    rw [hn]
    simp only [P8240371955564311906.f1, SequenceMachineLib.memo_apply]
    have hg : Nat.gcd (2 * (2 * t + 1) + 1) (2 * t + 1) = 1 := by
      apply hgcd_one
      intro d hd1 hd2
      have hd3 : d ∣ (2 * t + 1) * 2 := dvd_mul_of_dvd_left hd2 2
      have h := hdvd_sub hd1 hd3 (by omega)
      have heq : (2 * (2 * t + 1) + 1) - (2 * t + 1) * 2 = 1 := by omega
      rwa [heq] at h
    rw [hfloor_odd (2 * t + 1), hgcd_cast, hg]
    norm_num
  have hf0val : P8240371955564311906.f1 0 = 0 := by
    simp [P8240371955564311906.f1]
  have hf1val : P8240371955564311906.f1 1 = 1 := by
    simpa using hf_mod1 0
  have hf2val : P8240371955564311906.f1 2 = 4 := by
    simpa using hf_mod2 0
  have hf3val : P8240371955564311906.f1 3 = 1 := by
    simpa using hf_mod3 0
  have hf4val : P8240371955564311906.f1 4 = 1 := by
    simpa using hf_mod0 1 (by norm_num)
  have ha0 : P8240371955564311906.a 0 = 0 := by
    simp [P8240371955564311906.a, hf0val]
  have ha1 : P8240371955564311906.a 1 = 1 := by
    simp [P8240371955564311906.a, Finset.sum_range_succ, hf0val, hf1val]
  have ha2 : P8240371955564311906.a 2 = 5 := by
    simp [P8240371955564311906.a, Finset.sum_range_succ, hf0val, hf1val, hf2val]
  have ha3 : P8240371955564311906.a 3 = 6 := by
    simp [P8240371955564311906.a, Finset.sum_range_succ, hf0val, hf1val, hf2val, hf3val]
  have ha4 : P8240371955564311906.a 4 = 7 := by
    simp [P8240371955564311906.a, Finset.sum_range_succ, hf0val, hf1val, hf2val, hf3val, hf4val]
  have hr0 : A047322.P466462821680906753.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 1, 5, 6, 7] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (show 0 < [0, 1, 5, 6, 7].length by norm_num)
    simpa [A047322.P466462821680906753.a] using h
  have hr1 : A047322.P466462821680906753.a 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 1, 5, 6, 7] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (show 1 < [0, 1, 5, 6, 7].length by norm_num)
    simpa [A047322.P466462821680906753.a] using h
  have hr2 : A047322.P466462821680906753.a 2 = 5 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 1, 5, 6, 7] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (show 2 < [0, 1, 5, 6, 7].length by norm_num)
    simpa [A047322.P466462821680906753.a] using h
  have hr3 : A047322.P466462821680906753.a 3 = 6 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 1, 5, 6, 7] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (show 3 < [0, 1, 5, 6, 7].length by norm_num)
    simpa [A047322.P466462821680906753.a] using h
  have hr4 : A047322.P466462821680906753.a 4 = 7 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 1, 5, 6, 7] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (show 4 < [0, 1, 5, 6, 7].length by norm_num)
    simpa [A047322.P466462821680906753.a] using h
  have hf_period : ∀ n : ℕ, 5 ≤ n → P8240371955564311906.f1 n = P8240371955564311906.f1 (n - 4) := by
    intro n hn
    obtain ⟨t, r, hr, hk_eq⟩ : ∃ t r, r < 4 ∧ n - 4 = 4 * t + r := ⟨(n - 4) / 4, (n - 4) % 4, Nat.mod_lt _ (by norm_num), by omega⟩
    have hn_eq : n = 4 * t + r + 4 := by omega
    rw [hk_eq, hn_eq]
    interval_cases r
    · have ht : 1 ≤ t := by omega
      simp only [add_zero]
      rw [show 4 * t + 4 = 4 * (t + 1) by ring, hf_mod0 (t + 1) (by omega), hf_mod0 t ht]
    · rw [show 4 * t + 1 + 4 = 4 * (t + 1) + 1 by ring, hf_mod1 (t + 1), hf_mod1 t]
    · rw [show 4 * t + 2 + 4 = 4 * (t + 1) + 2 by ring, hf_mod2 (t + 1), hf_mod2 t]
    · rw [show 4 * t + 3 + 4 = 4 * (t + 1) + 3 by ring, hf_mod3 (t + 1), hf_mod3 t]
  have ha_succ : ∀ m : ℕ, P8240371955564311906.a (m + 1) = P8240371955564311906.a m + P8240371955564311906.f1 (m + 1) := by
    intro m
    simp only [P8240371955564311906.a, SequenceMachineLib.memo_apply]
    exact Finset.sum_range_succ _ _
  have key : ∀ n : ℕ, (P8240371955564311906.a n : ℤ) = A047322.P466462821680906753.a n := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n ih
    by_cases hn5 : 5 ≤ n
    · have hrec : A047322.P466462821680906753.a n =
          A047322.P466462821680906753.a (n - 1) +
          A047322.P466462821680906753.a (n - 4) -
          A047322.P466462821680906753.a (n - 5) := by
        have h := SequenceMachineLib.rec_of_le (α := ℤ) [0, 1, 5, 6, 7] (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n := n) (by simpa using hn5)
        simpa [A047322.P466462821680906753.a, show n - 1 < n by omega, show n - 4 < n by omega, show n - 5 < n by omega] using h
      have han_eq : P8240371955564311906.a n = P8240371955564311906.a (n - 1) + P8240371955564311906.f1 n := by
        have h := ha_succ (n - 1)
        rwa [show n - 1 + 1 = n by omega] at h
      have ha4_eq : P8240371955564311906.a (n - 4) = P8240371955564311906.a (n - 5) + P8240371955564311906.f1 (n - 4) := by
        have h := ha_succ (n - 5)
        rwa [show n - 5 + 1 = n - 4 by omega] at h
      have han_cast : (P8240371955564311906.a n : ℤ) = (P8240371955564311906.a (n - 1) : ℤ) + (P8240371955564311906.f1 n : ℤ) := by
        exact_mod_cast han_eq
      have ha4_cast : (P8240371955564311906.a (n - 4) : ℤ) = (P8240371955564311906.a (n - 5) : ℤ) + (P8240371955564311906.f1 (n - 4) : ℤ) := by
        exact_mod_cast ha4_eq
      have hf_cast : (P8240371955564311906.f1 n : ℤ) = (P8240371955564311906.f1 (n - 4) : ℤ) := by
        exact_mod_cast hf_period n hn5
      have ha4_A : A047322.P466462821680906753.a (n - 4) = A047322.P466462821680906753.a (n - 5) + (P8240371955564311906.f1 (n - 4) : ℤ) := by
        rw [← ih (n - 4) (by omega), ← ih (n - 5) (by omega)]
        exact ha4_cast
      rw [han_cast, hrec, ih (n - 1) (by omega), hf_cast, ha4_A]
      ring
    · have hnlt : n < 5 := by omega
      interval_cases n
      · rw [ha0, hr0]
        norm_num
      · rw [ha1, hr1]
        norm_num
      · rw [ha2, hr2]
        norm_num
      · rw [ha3, hr3]
        norm_num
      · rw [ha4, hr4]
        norm_num
  intro n
  simpa [A047322] using key n
