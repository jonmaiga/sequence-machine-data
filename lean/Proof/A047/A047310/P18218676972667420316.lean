import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `(A047569(n+1)+n)/2` -/
theorem A047310.P18218676972667420316.correct : A047310.P18218676972667420316.Spec := by
  show ∀ n, A047310.P18218676972667420316.a n = (A047310 (n + 1) : ℚ)
  intro n
  have hfloor : ∀ m : ℤ, ⌊(m : ℚ) / 6⌋ = m / 6 := by
    intro m
    rw [Int.floor_eq_iff]
    have h1 : 6 * (m / 6) ≤ m := by omega
    have h2 : m < 6 * (m / 6) + 6 := by omega
    have h1q : (6 : ℚ) * (((m / 6 : ℤ)) : ℚ) ≤ (m : ℚ) := by exact_mod_cast h1
    have h2q : (m : ℚ) < (6 : ℚ) * (((m / 6 : ℤ)) : ℚ) + 6 := by exact_mod_cast h2
    constructor <;> linarith
  have hfn : ⌊(((n : ℤ) : ℚ) - 2) / 6⌋ = ((n : ℤ) - 2) / 6 := by
    have h := hfloor ((n : ℤ) - 2)
    have hcast : (((n : ℤ) - 2 : ℤ) : ℚ) = ((n : ℤ) : ℚ) - 2 := by
      rw [Int.cast_sub, Int.cast_ofNat]
    rw [hcast] at h
    exact h
  have key : ∀ k : ℕ, A047569.P935203125491182790.a k = (k : ℤ) + 2 + 2 * (((k : ℤ) - 2) / 6) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 7
      · interval_cases k <;> norm_num [A047569.P935203125491182790.a, SequenceMachineLib.rec_of_lt]
      · have hk7 : 7 ≤ k := by omega
        have hstep := SequenceMachineLib.rec_of_le ([0, 1, 4, 5, 6, 7, 8] : List ℤ)
          (fun n a => a (n - 1) + a (n - 6) - a (n - 7))
          (show ([0, 1, 4, 5, 6, 7, 8] : List ℤ).length ≤ k by
            have hlen : ([0, 1, 4, 5, 6, 7, 8] : List ℤ).length = 7 := rfl
            omega)
        have hrec : A047569.P935203125491182790.a k = A047569.P935203125491182790.a (k - 1) + A047569.P935203125491182790.a (k - 6) - A047569.P935203125491182790.a (k - 7) := by
          unfold A047569.P935203125491182790.a
          rw [hstep]
          simp [show k - 1 < k by omega, show k - 6 < k by omega, show k - 7 < k by omega]
        rw [hrec, ih (k - 1) (by omega), ih (k - 6) (by omega), ih (k - 7) (by omega)]
        omega
  unfold A047310.P18218676972667420316.a A047310 A047310.P10678796183830068591.a A047569
  simp only [SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  rw [key n, hfn]
  push_cast
  ring
