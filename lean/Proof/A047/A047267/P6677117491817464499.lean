import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `3*n-3*floor(n/3)-n²%3` -/
theorem A047267.P6677117491817464499.correct : A047267.P6677117491817464499.Spec := by
  have hfloor : ∀ m : ℕ, ⌊(m : ℚ) / 3⌋ = ((m / 3 : ℕ) : ℤ) := by
    intro m
    rw [Int.floor_eq_iff]
    simp only [Int.cast_natCast]
    have h1n : m / 3 * 3 ≤ m := Nat.div_mul_le_self m 3
    have h2n : m < (m / 3 + 1) * 3 := by omega
    have h1 : ((m / 3 : ℕ) : ℚ) * 3 ≤ (m : ℚ) := by exact_mod_cast h1n
    have h2 : (m : ℚ) < (((m / 3 : ℕ) : ℚ) + 1) * 3 := by exact_mod_cast h2n
    constructor <;> linarith
  have hF : ∀ m : ℕ, A047267.P6677117491817464499.a m =
      3 * (m : ℤ) - 3 * ((m / 3 : ℕ) : ℤ) - ((m ^ 2 % 3 : ℕ) : ℤ) := by
    intro m
    simp only [A047267.P6677117491817464499.a, SequenceMachineLib.memo_apply]
    rw [hfloor m]
  have hrecF : ∀ m : ℕ, 4 ≤ m →
      A047267.P6677117491817464499.a m =
      A047267.P6677117491817464499.a (m - 1) +
      A047267.P6677117491817464499.a (m - 3) -
      A047267.P6677117491817464499.a (m - 4) := by
    intro m hm
    rw [hF m, hF (m - 1), hF (m - 3), hF (m - 4)]
    have hr : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
    rcases hr with hr | hr | hr
    · have e1 : (m - 1) / 3 = m / 3 - 1 := by omega
      have e3 : (m - 3) / 3 = m / 3 - 1 := by omega
      have e4 : (m - 4) / 3 = m / 3 - 2 := by omega
      have s0 : m ^ 2 % 3 = 0 := by norm_num [Nat.pow_mod, hr]
      have s1 : (m - 1) ^ 2 % 3 = 1 := by
        have hm1 : (m - 1) % 3 = 2 := by omega
        norm_num [Nat.pow_mod, hm1]
      have s3 : (m - 3) ^ 2 % 3 = 0 := by
        have hm3 : (m - 3) % 3 = 0 := by omega
        norm_num [Nat.pow_mod, hm3]
      have s4 : (m - 4) ^ 2 % 3 = 1 := by
        have hm4 : (m - 4) % 3 = 2 := by omega
        norm_num [Nat.pow_mod, hm4]
      rw [e1, e3, e4, s0, s1, s3, s4]
      omega
    · have e1 : (m - 1) / 3 = m / 3 := by omega
      have e3 : (m - 3) / 3 = m / 3 - 1 := by omega
      have e4 : (m - 4) / 3 = m / 3 - 1 := by omega
      have s0 : m ^ 2 % 3 = 1 := by norm_num [Nat.pow_mod, hr]
      have s1 : (m - 1) ^ 2 % 3 = 0 := by
        have hm1 : (m - 1) % 3 = 0 := by omega
        norm_num [Nat.pow_mod, hm1]
      have s3 : (m - 3) ^ 2 % 3 = 1 := by
        have hm3 : (m - 3) % 3 = 1 := by omega
        norm_num [Nat.pow_mod, hm3]
      have s4 : (m - 4) ^ 2 % 3 = 0 := by
        have hm4 : (m - 4) % 3 = 0 := by omega
        norm_num [Nat.pow_mod, hm4]
      rw [e1, e3, e4, s0, s1, s3, s4]
      omega
    · have e1 : (m - 1) / 3 = m / 3 := by omega
      have e3 : (m - 3) / 3 = m / 3 - 1 := by omega
      have e4 : (m - 4) / 3 = m / 3 - 1 := by omega
      have s0 : m ^ 2 % 3 = 1 := by norm_num [Nat.pow_mod, hr]
      have s1 : (m - 1) ^ 2 % 3 = 1 := by
        have hm1 : (m - 1) % 3 = 1 := by omega
        norm_num [Nat.pow_mod, hm1]
      have s3 : (m - 3) ^ 2 % 3 = 1 := by
        have hm3 : (m - 3) % 3 = 2 := by omega
        norm_num [Nat.pow_mod, hm3]
      have s4 : (m - 4) ^ 2 % 3 = 1 := by
        have hm4 : (m - 4) % 3 = 1 := by omega
        norm_num [Nat.pow_mod, hm4]
      rw [e1, e3, e4, s0, s1, s3, s4]
      omega
  have haB : ∀ k : ℕ, A047267.P9445888636316524669.a k =
      SequenceMachineLib.rec ([0, 2, 5, 6] : List ℤ)
        (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) k := fun k => rfl
  have hrecB : ∀ m : ℕ, 4 ≤ m →
      A047267.P9445888636316524669.a m =
      A047267.P9445888636316524669.a (m - 1) +
      A047267.P9445888636316524669.a (m - 3) -
      A047267.P9445888636316524669.a (m - 4) := by
    intro m hm
    have h := SequenceMachineLib.rec_of_le ([0, 2, 5, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := m) (by simpa using hm)
    have h1 : m - 1 < m := by omega
    have h3 : m - 3 < m := by omega
    have h4 : m - 4 < m := by omega
    rw [haB m, haB (m - 1), haB (m - 3), haB (m - 4)]
    simpa [h1, h3, h4] using h
  have hb0 : A047267.P9445888636316524669.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 5, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by decide)
    rw [haB 0]
    simpa using h
  have hb1 : A047267.P9445888636316524669.a 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 5, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by decide)
    rw [haB 1]
    simpa using h
  have hb2 : A047267.P9445888636316524669.a 2 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 5, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by decide)
    rw [haB 2]
    simpa using h
  have hb3 : A047267.P9445888636316524669.a 3 = 6 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 2, 5, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by decide)
    rw [haB 3]
    simpa using h
  have key : ∀ n : ℕ, A047267.P6677117491817464499.a n =
      A047267.P9445888636316524669.a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 4
      · interval_cases n
        · rw [hb0, hF 0]; norm_num
        · rw [hb1, hF 1]; norm_num
        · rw [hb2, hF 2]; norm_num
        · rw [hb3, hF 3]; norm_num
      · have hm : 4 ≤ n := by omega
        rw [hrecF n hm, hrecB n hm, ih (n - 1) (by omega), ih (n - 3) (by omega),
          ih (n - 4) (by omega)]
  intro n
  rw [key n]
  simp [A047267]
