import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `a(n-3)+7` with `a(0)=0, a(1)=2, a(2)=4` -/
theorem A047349.P12355229248636043928.correct : A047349.P12355229248636043928.Spec := by
  intro n
  have ha0 : P12355229248636043928.a 0 = 0 := by
    show SequenceMachineLib.rec ([0, 2, 4] : List ℕ) (fun n a => a (n - 3) + 7) 0 = 0
    rw [SequenceMachineLib.rec_of_lt _ _ (by decide)]
    norm_num
  have ha1 : P12355229248636043928.a 1 = 2 := by
    show SequenceMachineLib.rec ([0, 2, 4] : List ℕ) (fun n a => a (n - 3) + 7) 1 = 2
    rw [SequenceMachineLib.rec_of_lt _ _ (by decide)]
    norm_num
  have ha2 : P12355229248636043928.a 2 = 4 := by
    show SequenceMachineLib.rec ([0, 2, 4] : List ℕ) (fun n a => a (n - 3) + 7) 2 = 4
    rw [SequenceMachineLib.rec_of_lt _ _ (by decide)]
    norm_num
  have ha : ∀ k, P12355229248636043928.a k = 7 * (k / 3) + 2 * (k % 3) := by
    intro k
    refine Nat.strong_induction_on k ?_
    intro k IH
    by_cases hk : k < 3
    · interval_cases k <;> norm_num [ha0, ha1, ha2]
    · have hk3 : 3 ≤ k := by omega
      have hle : ([0, 2, 4] : List ℕ).length ≤ k := by simpa using hk3
      have hrec : P12355229248636043928.a k = P12355229248636043928.a (k - 3) + 7 := by
        show SequenceMachineLib.rec ([0, 2, 4] : List ℕ) (fun n a => a (n - 3) + 7) k =
          SequenceMachineLib.rec ([0, 2, 4] : List ℕ) (fun n a => a (n - 3) + 7) (k - 3) + 7
        rw [SequenceMachineLib.rec_of_le _ _ hle]
        simp [show k - 3 < k by omega]
      rw [hrec, IH (k - 3) (by omega)]
      have h1 : 1 ≤ k / 3 := by omega
      have h2 : (k - 3) / 3 = k / 3 - 1 := by omega
      have h3 : (k - 3) % 3 = k % 3 := by omega
      omega
  rw [ha n]
  have hfloor : ⌊(n : ℚ) / 3⌋ = ((n / 3 : ℕ) : ℤ) := by
    have hcast : (n : ℚ) = 3 * ((n / 3 : ℕ) : ℚ) + ((n % 3 : ℕ) : ℚ) := by
      have h : n = 3 * (n / 3) + n % 3 := by omega
      have h2 : (n : ℚ) = ((3 * (n / 3) + n % 3 : ℕ) : ℚ) := by exact_mod_cast h
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h2
      exact h2
    have hmodlt : ((n % 3 : ℕ) : ℚ) < 3 := by
      exact_mod_cast Nat.mod_lt n (show 0 < 3 by norm_num)
    have hmod0 : (0 : ℚ) ≤ ((n % 3 : ℕ) : ℚ) := by positivity
    rw [Int.floor_eq_iff]
    simp only [Int.cast_natCast]
    constructor <;> linarith
  show ((7 * (n / 3) + 2 * (n % 3) : ℕ) : ℤ) = ⌊(n : ℚ) / 3⌋ + (2 * (n : ℤ))
  rw [hfloor]
  have hnZ : (n : ℤ) = 3 * ((n / 3 : ℕ) : ℤ) + ((n % 3 : ℕ) : ℤ) := by
    have h : n = 3 * (n / 3) + n % 3 := by omega
    have h2 : (n : ℤ) = ((3 * (n / 3) + n % 3 : ℕ) : ℤ) := by exact_mod_cast h
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h2
    exact h2
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  rw [hnZ]
  ring
