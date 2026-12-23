import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[floor(a(n-5))]` with `a(0)=0, a(1)=1, a(2)=1, a(3)=1, a(4)=1, a(5)=3` -/
theorem A047337.P17608924355387719118.correct : A047337.P17608924355387719118.Spec := by
  unfold P17608924355387719118.Spec
  have hf0 : P17608924355387719118.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 1, 1, 1, 3] : List ℕ)
      (fun n f1 => f1 (n - 5)) (show (0 : ℕ) < ([0, 1, 1, 1, 1, 3] : List ℕ).length by decide)
    exact h
  have hf1 : P17608924355387719118.f1 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 1, 1, 1, 3] : List ℕ)
      (fun n f1 => f1 (n - 5)) (show (1 : ℕ) < ([0, 1, 1, 1, 1, 3] : List ℕ).length by decide)
    exact h
  have hf2 : P17608924355387719118.f1 2 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 1, 1, 1, 3] : List ℕ)
      (fun n f1 => f1 (n - 5)) (show (2 : ℕ) < ([0, 1, 1, 1, 1, 3] : List ℕ).length by decide)
    exact h
  have hf3 : P17608924355387719118.f1 3 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 1, 1, 1, 3] : List ℕ)
      (fun n f1 => f1 (n - 5)) (show (3 : ℕ) < ([0, 1, 1, 1, 1, 3] : List ℕ).length by decide)
    exact h
  have hf4 : P17608924355387719118.f1 4 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 1, 1, 1, 3] : List ℕ)
      (fun n f1 => f1 (n - 5)) (show (4 : ℕ) < ([0, 1, 1, 1, 1, 3] : List ℕ).length by decide)
    exact h
  have hf5 : P17608924355387719118.f1 5 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 1, 1, 1, 3] : List ℕ)
      (fun n f1 => f1 (n - 5)) (show (5 : ℕ) < ([0, 1, 1, 1, 1, 3] : List ℕ).length by decide)
    exact h
  have hstep : ∀ n : ℕ, 6 ≤ n → P17608924355387719118.f1 n = P17608924355387719118.f1 (n - 5) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le ([0, 1, 1, 1, 1, 3] : List ℕ)
      (fun n f1 => f1 (n - 5)) (show ([0, 1, 1, 1, 1, 3] : List ℕ).length ≤ n by simpa using hn)
    simp [show n - 5 < n by omega] at h
    exact h
  have hf_formula : ∀ n : ℕ, P17608924355387719118.f1 n =
      if n = 0 then 0 else if n % 5 = 0 then 3 else 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 6
      · interval_cases n <;> simp [hf0, hf1, hf2, hf3, hf4, hf5]
      · have hn6 : 6 ≤ n := by omega
        rw [hstep n hn6, ih (n - 5) (by omega)]
        have hmod : (n - 5) % 5 = n % 5 := by omega
        simp [show n - 5 ≠ 0 by omega, show n ≠ 0 by omega, hmod]
  have ha_succ : ∀ n : ℕ, P17608924355387719118.a (n + 1) =
      P17608924355387719118.a n + P17608924355387719118.f1 (n + 1) := by
    intro n
    simp only [P17608924355387719118.a, SequenceMachineLib.memo_apply]
    rw [Finset.sum_range_succ]
  have ha_formula : ∀ n : ℕ, P17608924355387719118.a n = 7 * (n / 5) + n % 5 := by
    intro n
    induction n with
    | zero => simp [P17608924355387719118.a, hf0]
    | succ n ih =>
      rw [ha_succ n, ih, hf_formula (n + 1)]
      by_cases hmod : (n + 1) % 5 = 0
      · have h1 : (n + 1) / 5 = n / 5 + 1 := by omega
        have h2 : n % 5 = 4 := by omega
        rw [if_neg (show n + 1 ≠ 0 by omega), if_pos hmod, h1, h2, hmod]
        omega
      · have h1 : (n + 1) / 5 = n / 5 := by omega
        have h2 : (n + 1) % 5 = n % 5 + 1 := by omega
        rw [if_neg (show n + 1 ≠ 0 by omega), if_neg hmod, h1, h2]
        omega
  have key : ∀ q r : ℕ, r < 5 →
      ((7 * q + r : ℕ) : ℤ) =
        ⌊(7 : ℚ) / 6 * (⌊(6 * (((5 * q + r : ℕ)) : ℚ)) / 5⌋ : ℚ)⌋ := by
    intro q r hr
    have hr0 : (0 : ℚ) ≤ (r : ℚ) := by positivity
    have hr5 : (r : ℚ) < 5 := by exact_mod_cast hr
    have hinner : ⌊(6 * (((5 * q + r : ℕ)) : ℚ)) / 5⌋ = 6 * (q : ℤ) + (r : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    rw [hinner]
    symm
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  intro n
  have hn : n = 5 * (n / 5) + n % 5 := by omega
  have hkey := key (n / 5) (n % 5) (Nat.mod_lt n (by norm_num))
  rw [← hn] at hkey
  rw [ha_formula n]
  simp only [A047337, show n + 1 - 1 = n by omega,
    A047337.P7049335754857642427.a, SequenceMachineLib.memo_apply]
  exact hkey
