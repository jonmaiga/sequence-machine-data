import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `7*(n+1)-a(n-1)-10` with `a(0)=0` -/
theorem A047345.P10043054136369582166.correct : A047345.P10043054136369582166.Spec := by
  unfold A047345.P10043054136369582166.Spec
  intro n
  have hceil_even : ∀ k : ℕ, ⌈(7 * ((2 * k : ℕ) : ℚ)) / 2⌉ = 7 * (k : ℤ) := by
    intro k
    rw [Int.ceil_eq_iff]
    push_cast
    constructor <;> linarith
  have hceil_odd : ∀ k : ℕ, ⌈(7 * ((2 * k + 1 : ℕ) : ℚ)) / 2⌉ = 7 * (k : ℤ) + 4 := by
    intro k
    rw [Int.ceil_eq_iff]
    push_cast
    constructor <;> linarith
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n = 0
    · subst hn
      have h0 : A047345.P10043054136369582166.a 0 = 0 := by
        have h := SequenceMachineLib.rec_of_lt [0]
          (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 10)
          (show (0 : ℕ) < [0].length by simp)
        simpa [A047345.P10043054136369582166.a] using h
      rw [h0]
      simp [A047345, A047345.P6949138983340683766.a]
    · have hn1 : 1 ≤ n := by omega
      have hlt : n - 1 < n := by omega
      have hrec : A047345.P10043054136369582166.a n =
          (7 * (n + 1) : ℤ) - A047345.P10043054136369582166.a (n - 1) - 10 := by
        have h := SequenceMachineLib.rec_of_le [0]
          (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 10)
          (by simpa using hn1)
        simpa [A047345.P10043054136369582166.a, hlt] using h
      have ih' := ih (n - 1) (by omega)
      have e : n - 1 + 1 = n := by omega
      rw [e] at ih'
      rw [hrec, ih']
      simp only [A047345, A047345.P6949138983340683766.a,
        SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
      by_cases hpar : n % 2 = 0
      · obtain ⟨k, hk⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
        obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        subst hk
        subst hk'
        have hsub : 2 * (k' + 1) - 1 = 2 * k' + 1 := by omega
        rw [hsub, hceil_odd k', hceil_even (k' + 1)]
        push_cast
        ring
      · have hpar1 : n % 2 = 1 := by omega
        obtain ⟨k, hk⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
        subst hk
        have hsub : 2 * k + 1 - 1 = 2 * k := by omega
        rw [hsub, hceil_odd k, hceil_even k]
        push_cast
        ring
