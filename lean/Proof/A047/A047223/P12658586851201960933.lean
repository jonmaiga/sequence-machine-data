import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `a(n-3)+5` with `a(0)=1, a(1)=2, a(2)=3` -/
theorem A047223.P12658586851201960933.correct : A047223.P12658586851201960933.Spec := by
  intro n
  have ha0 : P12658586851201960933.a 0 = 1 :=
    SequenceMachineLib.rec_of_lt [1, 2, 3] (fun n a => a (n - 3) + 5) (by decide)
  have ha1 : P12658586851201960933.a 1 = 2 :=
    SequenceMachineLib.rec_of_lt [1, 2, 3] (fun n a => a (n - 3) + 5) (by decide)
  have ha2 : P12658586851201960933.a 2 = 3 :=
    SequenceMachineLib.rec_of_lt [1, 2, 3] (fun n a => a (n - 3) + 5) (by decide)
  have hA : ∀ n : ℕ, A047223 (n + 1) = 2 * ⌊(n : ℚ) / 3⌋ + ((n : ℤ) + 1) := by
    intro n
    simp [A047223, A047223.P7534616584620956338.a]
  have hf0 : ⌊((0 : ℕ) : ℚ) / 3⌋ = 0 := by
    rw [Int.floor_eq_iff]
    norm_num
  have hf1 : ⌊((1 : ℕ) : ℚ) / 3⌋ = 0 := by
    rw [Int.floor_eq_iff]
    norm_num
  have hf2 : ⌊((2 : ℕ) : ℚ) / 3⌋ = 0 := by
    rw [Int.floor_eq_iff]
    norm_num
  have hf : ∀ k : ℕ, ⌊((k : ℚ) + 3) / 3⌋ = ⌊(k : ℚ) / 3⌋ + 1 := by
    intro k
    have hcast : ((k : ℚ) + 3) / 3 = (k : ℚ) / 3 + 1 := by ring
    rw [hcast]
    exact Int.floor_add_one _
  have hR : ∀ k : ℕ, A047223 (k + 3 + 1) = A047223 (k + 1) + 5 := by
    intro k
    rw [hA (k + 3), hA k]
    have hcast : (((k + 3 : ℕ) : ℚ)) = (k : ℚ) + 3 := by simp
    rw [hcast, hf k]
    push_cast
    ring
  have hstep : ∀ k : ℕ, P12658586851201960933.a (k + 3) = P12658586851201960933.a k + 5 := by
    intro k
    have hlen : [1, 2, 3].length ≤ k + 3 := by
      show 3 ≤ k + 3
      omega
    have hrec := SequenceMachineLib.rec_of_le [1, 2, 3] (fun n a => a (n - 3) + 5) (n := k + 3) hlen
    have hk : k < k + 3 := by omega
    simp [hk] at hrec
    simpa [P12658586851201960933.a] using hrec
  have key : ∀ k : ℕ,
      (P12658586851201960933.a k : ℤ) = A047223 (k + 1) ∧
      (P12658586851201960933.a (k + 1) : ℤ) = A047223 (k + 1 + 1) ∧
      (P12658586851201960933.a (k + 2) : ℤ) = A047223 (k + 2 + 1) := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, ?_, ?_⟩
      · show (P12658586851201960933.a 0 : ℤ) = A047223 (0 + 1)
        rw [ha0, hA 0, hf0]
        norm_num
      · show (P12658586851201960933.a 1 : ℤ) = A047223 (1 + 1)
        rw [ha1, hA 1, hf1]
        norm_num
      · show (P12658586851201960933.a 2 : ℤ) = A047223 (2 + 1)
        rw [ha2, hA 2, hf2]
        norm_num
    | succ k ih =>
      refine ⟨ih.2.1, ih.2.2, ?_⟩
      show (P12658586851201960933.a (k + 3) : ℤ) = A047223 (k + 3 + 1)
      rw [hstep k]
      push_cast
      rw [hR k, ih.1]
  exact (key n).1
