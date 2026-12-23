import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `Δ[(1-n)²-gcd(3, n)/2]` -/
theorem A047240.P3286609261486023786.correct : A047240.P3286609261486023786.Spec := by
  intro n
  obtain ⟨k, r, hr3, hn⟩ : ∃ k r, r < 3 ∧ n = 3 * k + r := ⟨n / 3, n % 3, Nat.mod_lt n (by norm_num), (Nat.div_add_mod n 3).symm⟩
  subst hn
  have hr0 : (0 : ℚ) ≤ (r : ℚ) := by exact_mod_cast Nat.zero_le r
  have hrQ : (r : ℚ) < 3 := by exact_mod_cast hr3
  have hdiv : (((3 * k + r : ℕ) : ℚ) / 3) = (k : ℚ) + (r : ℚ) / 3 := by
    push_cast
    ring
  have hfloor : ⌊(((3 * k + r : ℕ) : ℚ) / 3)⌋ = (k : ℤ) := by
    rw [Int.floor_eq_iff]
    simp only [Int.cast_natCast]
    rw [hdiv]
    constructor <;> linarith
  have hsub : 3 * k + r + 1 - 1 = 3 * k + r := by omega
  interval_cases r
  · have hmod_n : (3 * k + 0) % 3 = 0 := by omega
    have hmod_n1 : (3 * k + 0 + 1) % 3 = 1 := by omega
    have hg_n : Nat.gcd 3 (3 * k + 0) = 3 := by rw [Nat.gcd_rec, hmod_n]; decide
    have hg_n1 : Nat.gcd 3 (3 * k + 0 + 1) = 1 := by rw [Nat.gcd_rec, hmod_n1]; decide
    simp only [P3286609261486023786.a, P3286609261486023786.f1, A047240, A047240.P12426326229461583847.a, SequenceMachineLib.memo_apply, hsub]
    rw [hg_n, hg_n1, hfloor]
    push_cast
    ring
  · have hmod_n : (3 * k + 1) % 3 = 1 := by omega
    have hmod_n1 : (3 * k + 1 + 1) % 3 = 2 := by omega
    have hg_n : Nat.gcd 3 (3 * k + 1) = 1 := by rw [Nat.gcd_rec, hmod_n]; decide
    have hg_n1 : Nat.gcd 3 (3 * k + 1 + 1) = 1 := by rw [Nat.gcd_rec, hmod_n1]; decide
    simp only [P3286609261486023786.a, P3286609261486023786.f1, A047240, A047240.P12426326229461583847.a, SequenceMachineLib.memo_apply, hsub]
    rw [hg_n, hg_n1, hfloor]
    push_cast
    ring
  · have hmod_n : (3 * k + 2) % 3 = 2 := by omega
    have hmod_n1 : (3 * k + 2 + 1) % 3 = 0 := by omega
    have hg_n : Nat.gcd 3 (3 * k + 2) = 1 := by rw [Nat.gcd_rec, hmod_n]; decide
    have hg_n1 : Nat.gcd 3 (3 * k + 2 + 1) = 3 := by rw [Nat.gcd_rec, hmod_n1]; decide
    simp only [P3286609261486023786.a, P3286609261486023786.f1, A047240, A047240.P12426326229461583847.a, SequenceMachineLib.memo_apply, hsub]
    rw [hg_n, hg_n1, hfloor]
    push_cast
    ring
