import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `(6*n-(1+(-1)^(n+1))*(-1)^((n+1)*(1+(-1)^(n+1))/4))/4` -/
theorem A047229.P8778155829382993675.correct : A047229.P8778155829382993675.Spec := by
  intro n
  have hreal_even : ∀ n : ℕ, Even n → (-1 : ℝ) ^ (n + 1) = -1 := by
    intro n hn
    obtain ⟨m, rfl⟩ := hn
    rw [show m + m + 1 = 2 * m + 1 by ring, pow_add, pow_mul]
    norm_num
  have hreal_odd : ∀ n : ℕ, Odd n → (-1 : ℝ) ^ (n + 1) = 1 := by
    intro n hn
    obtain ⟨m, rfl⟩ := hn
    rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, pow_mul]
    norm_num
  have hexp_odd : ∀ n : ℕ, Odd n → (((n + 1 : ℤ) * (1 + (-1) ^ (n + 1)) : ℚ) / 4 : ℝ) = (((n + 1) / 2 : ℕ) : ℝ) := by
    intro n hn
    obtain ⟨m, rfl⟩ := hn
    have hQ : (-1 : ℚ) ^ (2 * m + 1 + 1) = 1 := by
      rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, pow_mul]
      norm_num
    have hdiv : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    rw [hQ, hdiv]
    push_cast
    ring
  have hrpow : ∀ m : ℕ, (-1 : ℝ) ^ ((m : ℝ)) = (-1 : ℝ) ^ m := by
    intro m
    simp
  have hf0 : ∀ k : ℕ, P8778155829382993675.a (4 * k) = 6 * (k : ℝ) := by
    intro k
    have hpow := hreal_even (4 * k) ⟨2 * k, by ring⟩
    simp only [P8778155829382993675.a, SequenceMachineLib.memo_apply]
    rw [hpow]
    push_cast
    ring
  have hf1 : ∀ k : ℕ, P8778155829382993675.a (4 * k + 1) = 6 * (k : ℝ) + 2 := by
    intro k
    have hpowR := hreal_odd (4 * k + 1) ⟨2 * k, by ring⟩
    have hexp := hexp_odd (4 * k + 1) ⟨2 * k, by ring⟩
    have hdiv : (4 * k + 1 + 1) / 2 = 2 * k + 1 := by omega
    have hnpow : (-1 : ℝ) ^ (2 * k + 1) = -1 := by
      rw [pow_add, pow_mul]
      norm_num
    simp only [P8778155829382993675.a, SequenceMachineLib.memo_apply]
    rw [hpowR, hexp, hdiv, hrpow (2 * k + 1), hnpow]
    push_cast
    ring
  have hf2 : ∀ k : ℕ, P8778155829382993675.a (4 * k + 2) = 6 * (k : ℝ) + 3 := by
    intro k
    have hpow := hreal_even (4 * k + 2) ⟨2 * k + 1, by ring⟩
    simp only [P8778155829382993675.a, SequenceMachineLib.memo_apply]
    rw [hpow]
    push_cast
    ring
  have hf3 : ∀ k : ℕ, P8778155829382993675.a (4 * k + 3) = 6 * (k : ℝ) + 4 := by
    intro k
    have hpowR := hreal_odd (4 * k + 3) ⟨2 * k + 1, by ring⟩
    have hexp := hexp_odd (4 * k + 3) ⟨2 * k + 1, by ring⟩
    have hdiv : (4 * k + 3 + 1) / 2 = 2 * k + 2 := by omega
    have hnpow : (-1 : ℝ) ^ (2 * k + 2) = 1 := by
      rw [show 2 * k + 2 = 2 * (k + 1) by ring, pow_mul]
      norm_num
    simp only [P8778155829382993675.a, SequenceMachineLib.memo_apply]
    rw [hpowR, hexp, hdiv, hrpow (2 * k + 2), hnpow]
    push_cast
    ring
  have hf0c : P8778155829382993675.a 0 = 0 := by simpa using hf0 0
  have hf1c : P8778155829382993675.a 1 = 2 := by simpa using hf1 0
  have hf2c : P8778155829382993675.a 2 = 3 := by simpa using hf2 0
  have hf3c : P8778155829382993675.a 3 = 4 := by simpa using hf3 0
  have hf4c : P8778155829382993675.a 4 = 6 := by simpa using hf0 1
  have hb0 : P14164567933214653390.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 3, 4, 6] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (show 0 < ([0, 2, 3, 4, 6] : List ℤ).length by decide)
    show SequenceMachineLib.rec ([0, 2, 3, 4, 6] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) 0 = 0
    simpa using h
  have hb1 : P14164567933214653390.a 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 3, 4, 6] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (show 1 < ([0, 2, 3, 4, 6] : List ℤ).length by decide)
    show SequenceMachineLib.rec ([0, 2, 3, 4, 6] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) 1 = 2
    simpa using h
  have hb2 : P14164567933214653390.a 2 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 3, 4, 6] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (show 2 < ([0, 2, 3, 4, 6] : List ℤ).length by decide)
    show SequenceMachineLib.rec ([0, 2, 3, 4, 6] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) 2 = 3
    simpa using h
  have hb3 : P14164567933214653390.a 3 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 3, 4, 6] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (show 3 < ([0, 2, 3, 4, 6] : List ℤ).length by decide)
    show SequenceMachineLib.rec ([0, 2, 3, 4, 6] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) 3 = 4
    simpa using h
  have hb4 : P14164567933214653390.a 4 = 6 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 3, 4, 6] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (show 4 < ([0, 2, 3, 4, 6] : List ℤ).length by decide)
    show SequenceMachineLib.rec ([0, 2, 3, 4, 6] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) 4 = 6
    simpa using h
  have hbrec : ∀ n : ℕ, 5 ≤ n → P14164567933214653390.a n = P14164567933214653390.a (n - 1) + P14164567933214653390.a (n - 4) - P14164567933214653390.a (n - 5) := by
    intro n hn
    have h1 : n - 1 < n := by omega
    have h4 : n - 4 < n := by omega
    have h5 : n - 5 < n := by omega
    have h := SequenceMachineLib.rec_of_le ([0, 2, 3, 4, 6] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (show ([0, 2, 3, 4, 6] : List ℤ).length ≤ n by simpa using hn)
    show SequenceMachineLib.rec ([0, 2, 3, 4, 6] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) n = SequenceMachineLib.rec ([0, 2, 3, 4, 6] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n - 1) + SequenceMachineLib.rec ([0, 2, 3, 4, 6] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n - 4) - SequenceMachineLib.rec ([0, 2, 3, 4, 6] : List ℤ) (fun n a => a (n - 1) + a (n - 4) - a (n - 5)) (n - 5)
    simpa [h1, h4, h5] using h
  have aux : ∀ N n : ℕ, n < N → (P14164567933214653390.a n : ℝ) = P8778155829382993675.a n := by
    intro N
    induction N with
    | zero =>
      intro n hn
      exact absurd hn (Nat.not_lt_zero n)
    | succ N ih =>
      intro n hn
      by_cases hlt : n < 5
      · interval_cases n <;> simp [hb0, hb1, hb2, hb3, hb4, hf0c, hf1c, hf2c, hf3c, hf4c]
      · have hn5 : 5 ≤ n := by omega
        have e1 := ih (n - 1) (by omega)
        have e4 := ih (n - 4) (by omega)
        have e5 := ih (n - 5) (by omega)
        have hrecR : (P14164567933214653390.a n : ℝ) = (P14164567933214653390.a (n - 1) : ℝ) + (P14164567933214653390.a (n - 4) : ℝ) - (P14164567933214653390.a (n - 5) : ℝ) := by
          have hcc := congrArg (fun x : ℤ => (x : ℝ)) (hbrec n hn5)
          simpa using hcc
        rw [hrecR, e1, e4, e5]
        obtain ⟨k, r, hr, rfl⟩ : ∃ k r : ℕ, r < 4 ∧ n = 4 * k + r := ⟨n / 4, n % 4, Nat.mod_lt n (by decide), by omega⟩
        interval_cases r
        · simp only [add_zero]
          have hk : 2 ≤ k := by omega
          obtain ⟨k', rfl⟩ : ∃ k' : ℕ, k = k' + 2 := ⟨k - 2, by omega⟩
          have d1 : 4 * (k' + 2) - 1 = 4 * (k' + 1) + 3 := by omega
          have d4 : 4 * (k' + 2) - 4 = 4 * (k' + 1) := by omega
          have d5 : 4 * (k' + 2) - 5 = 4 * k' + 3 := by omega
          rw [d1, d4, d5, hf3 (k' + 1), hf0 (k' + 1), hf3 k', hf0 (k' + 2)]
          push_cast
          ring
        · have hk : 1 ≤ k := by omega
          obtain ⟨k', rfl⟩ : ∃ k' : ℕ, k = k' + 1 := ⟨k - 1, by omega⟩
          have d1 : 4 * (k' + 1) + 1 - 1 = 4 * (k' + 1) := by omega
          have d4 : 4 * (k' + 1) + 1 - 4 = 4 * k' + 1 := by omega
          have d5 : 4 * (k' + 1) + 1 - 5 = 4 * k' := by omega
          rw [d1, d4, d5, hf0 (k' + 1), hf1 k', hf0 k', hf1 (k' + 1)]
          push_cast
          ring
        · have hk : 1 ≤ k := by omega
          obtain ⟨k', rfl⟩ : ∃ k' : ℕ, k = k' + 1 := ⟨k - 1, by omega⟩
          have d1 : 4 * (k' + 1) + 2 - 1 = 4 * (k' + 1) + 1 := by omega
          have d4 : 4 * (k' + 1) + 2 - 4 = 4 * k' + 2 := by omega
          have d5 : 4 * (k' + 1) + 2 - 5 = 4 * k' + 1 := by omega
          rw [d1, d4, d5, hf1 (k' + 1), hf2 k', hf1 k', hf2 (k' + 1)]
          push_cast
          ring
        · have hk : 1 ≤ k := by omega
          obtain ⟨k', rfl⟩ : ∃ k' : ℕ, k = k' + 1 := ⟨k - 1, by omega⟩
          have d1 : 4 * (k' + 1) + 3 - 1 = 4 * (k' + 1) + 2 := by omega
          have d4 : 4 * (k' + 1) + 3 - 4 = 4 * k' + 3 := by omega
          have d5 : 4 * (k' + 1) + 3 - 5 = 4 * k' + 2 := by omega
          rw [d1, d4, d5, hf2 (k' + 1), hf3 k', hf2 k', hf3 (k' + 1)]
          push_cast
          ring
  have hfin := aux (n + 1) n (Nat.lt_succ_self n)
  rw [← hfin]
  simp only [A047229, Nat.add_sub_cancel]
