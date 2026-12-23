import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `round(or(3, n)/2+n)` -/
theorem A047247.P6473355771840834674.correct : A047247.P6473355771840834674.Spec := by
  intro n
  have hsucc : ∀ m j : ℕ, Nat.testBit m (j + 1) = Nat.testBit (m / 2) j := by
    intro m j
    simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, pow_succ']
  have hstep : ∀ m j : ℕ, Nat.testBit m (j + 2) = Nat.testBit (m / 4) j := by
    intro m j
    have h1 : Nat.testBit m (j + 2) = Nat.testBit (m / 2) (j + 1) := hsucc m (j + 1)
    have h2 : Nat.testBit (m / 2) (j + 1) = Nat.testBit ((m / 2) / 2) j := hsucc (m / 2) j
    have h3 : m / 2 / 2 = m / 4 := by omega
    rw [h1, h2, h3]
  have ht3 : ∀ j : ℕ, Nat.testBit 3 (j + 2) = false := by
    intro j
    have hlt : (3 : ℕ) < 2 ^ (j + 2) := by
      have hpos : 0 < (2 : ℕ) ^ j := by positivity
      have heq : (2 : ℕ) ^ (j + 2) = 4 * 2 ^ j := by
        rw [pow_add]
        ring
      omega
    simp [Nat.testBit, Nat.bodd, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]
  have hlor_gen : ∀ n : ℕ, Nat.lor 3 n = 4 * (n / 4) + 3 := by
    intro n
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      have hmod : (4 * (n / 4) + 3) % 2 = 1 := by omega
      simp [Nat.testBit_lor, Nat.testBit, Nat.bodd, hmod]
    | succ j =>
      cases j with
      | zero =>
        have hL : Nat.testBit (Nat.lor 3 n) 1 = true := by
          have h3 : Nat.testBit 3 1 = true := by decide
          simp [Nat.testBit_lor, h3]
        have hR : Nat.testBit (4 * (n / 4) + 3) 1 = true := by
          have e : Nat.testBit (4 * (n / 4) + 3) 1 =
              Nat.testBit ((4 * (n / 4) + 3) / 2) 0 := hsucc (4 * (n / 4) + 3) 0
          have hd : (4 * (n / 4) + 3) / 2 = 2 * (n / 4) + 1 := by omega
          have hmod : (2 * (n / 4) + 1) % 2 = 1 := by omega
          rw [e, hd]
          simp [Nat.testBit, Nat.bodd, hmod]
        rw [hL, hR]
      | succ j =>
        have ht3j : Nat.testBit 3 (j + 1 + 1) = false := ht3 j
        have hstep_n : Nat.testBit n (j + 1 + 1) = Nat.testBit (n / 4) j := hstep n j
        have hstep_m : Nat.testBit (4 * (n / 4) + 3) (j + 1 + 1) =
            Nat.testBit ((4 * (n / 4) + 3) / 4) j := hstep (4 * (n / 4) + 3) j
        have hd : (4 * (n / 4) + 3) / 4 = n / 4 := by omega
        simp [Nat.testBit_lor, ht3j, hstep_n, hstep_m, hd]
  have hB_def : ∀ n : ℕ, A047247.P1831666042334594370.a n =
      SequenceMachineLib.rec [2, 3, 4, 5] (fun n a => a (n - 4) + 6) n := by
    intro n
    rfl
  have hB0 : A047247.P1831666042334594370.a 0 = 2 := by
    have h := SequenceMachineLib.rec_of_lt [2, 3, 4, 5] (fun n a => a (n - 4) + 6)
      (show (0 : ℕ) < [2, 3, 4, 5].length by decide)
    rw [hB_def]
    simpa using h
  have hB1 : A047247.P1831666042334594370.a 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt [2, 3, 4, 5] (fun n a => a (n - 4) + 6)
      (show (1 : ℕ) < [2, 3, 4, 5].length by decide)
    rw [hB_def]
    simpa using h
  have hB2 : A047247.P1831666042334594370.a 2 = 4 := by
    have h := SequenceMachineLib.rec_of_lt [2, 3, 4, 5] (fun n a => a (n - 4) + 6)
      (show (2 : ℕ) < [2, 3, 4, 5].length by decide)
    rw [hB_def]
    simpa using h
  have hB3 : A047247.P1831666042334594370.a 3 = 5 := by
    have h := SequenceMachineLib.rec_of_lt [2, 3, 4, 5] (fun n a => a (n - 4) + 6)
      (show (3 : ℕ) < [2, 3, 4, 5].length by decide)
    rw [hB_def]
    simpa using h
  have hB_step : ∀ N : ℕ, 4 ≤ N →
      A047247.P1831666042334594370.a N = A047247.P1831666042334594370.a (N - 4) + 6 := by
    intro N hN
    have hle : [2, 3, 4, 5].length ≤ N := by simp; exact hN
    have h := SequenceMachineLib.rec_of_le [2, 3, 4, 5] (fun n a => a (n - 4) + 6) hle
    rw [hB_def N, hB_def (N - 4), h]
    simp [show N - 4 < N by omega]
  have hBform : ∀ t r : ℕ, r < 4 →
      A047247.P1831666042334594370.a (4 * t + r) = 2 + r + 6 * t := by
    intro t
    induction t with
    | zero =>
      intro r hr
      interval_cases r <;> simp [hB0, hB1, hB2, hB3]
    | succ t iht =>
      intro r hr
      show A047247.P1831666042334594370.a (4 * (t + 1) + r) = 2 + r + 6 * (t + 1)
      have hstep := hB_step (4 * (t + 1) + r) (by omega)
      have hsub : 4 * (t + 1) + r - 4 = 4 * t + r := by omega
      rw [hsub] at hstep
      rw [hstep, iht r hr]
      ring
  obtain ⟨t, r, hr, hn⟩ : ∃ t r : ℕ, r < 4 ∧ n = 4 * t + r :=
    ⟨n / 4, n % 4, Nat.mod_lt _ (by norm_num), by omega⟩
  subst hn
  have ha : P6473355771840834674.a (4 * t + r) =
      SequenceMachineLib.roundAway ((Nat.lor 3 (4 * t + r) : ℚ) / 2 + ((4 * t + r : ℕ) : ℚ)) := by
    simp [P6473355771840834674.a]
  have hA : A047247 (4 * t + r + 1) =
      (A047247.P1831666042334594370.a (4 * t + r) : ℤ) := by
    simp [A047247]
  have hlor_n : Nat.lor 3 (4 * t + r) = 4 * t + 3 := by
    have h := hlor_gen (4 * t + r)
    have hd : (4 * t + r) / 4 = t := by omega
    rw [hd] at h
    exact h
  rw [ha, hA, hlor_n, hBform t r hr]
  unfold SequenceMachineLib.roundAway
  rw [if_pos (by positivity : (0 : ℚ) ≤ ((4 * t + 3 : ℕ) : ℚ) / 2 + ((4 * t + r : ℕ) : ℚ))]
  rw [Int.floor_eq_iff]
  constructor <;> push_cast <;> linarith
