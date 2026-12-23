import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `7-round(-a(n-2))` with `a(0)=1, a(1)=5` -/
theorem A047383.P15439488932743211341.correct : A047383.P15439488932743211341.Spec := by
  intro n
  have ceil_add_seven : ∀ x : ℚ, ⌈x + 7⌉ = ⌈x⌉ + 7 := by
    intro x
    apply le_antisymm
    · rw [Int.ceil_le]
      push_cast
      have hx : x ≤ (⌈x⌉ : ℚ) := Int.le_ceil x
      linarith
    · have h1 : (⌈x⌉ : ℚ) < x + 1 := Int.ceil_lt_add_one x
      have h2 : x + 7 ≤ (⌈x + 7⌉ : ℚ) := Int.le_ceil (x + 7)
      have hlt : ((⌈x⌉ + 7 : ℤ) : ℚ) < ((⌈x + 7⌉ + 1 : ℤ) : ℚ) := by
        push_cast
        linarith
      have hlt_int : ⌈x⌉ + 7 < ⌈x + 7⌉ + 1 := by exact_mod_cast hlt
      omega
  have ha_step : ∀ k, 2 ≤ k →
      P15439488932743211341.a k = 7 - (-P15439488932743211341.a (k - 2)) := by
    intro k hk
    have hlt : k - 2 < k := by omega
    unfold P15439488932743211341.a
    rw [SequenceMachineLib.rec_of_le ([1, 5] : List ℤ) _ hk]
    simp [hlt]
  have hb_step : ∀ k, 2 ≤ k →
      P13166064916328592741.a k = P13166064916328592741.a (k - 2) + 7 := by
    intro k hk
    have heq : (7 * (k : ℚ) + 2) / 2 = (7 * ((k - 2 : ℕ) : ℚ) + 2) / 2 + 7 := by
      rw [Nat.cast_sub hk]
      push_cast
      ring
    unfold P13166064916328592741.a
    simp only [SequenceMachineLib.memo_apply]
    rw [heq, ceil_add_seven]
  have key : ∀ k, P15439488932743211341.a k =
      P13166064916328592741.a k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk : k < 2
      · interval_cases k <;>
          norm_num [P15439488932743211341.a, P13166064916328592741.a,
            SequenceMachineLib.rec_of_lt, SequenceMachineLib.memo_apply]
      · have hk2 : 2 ≤ k := by omega
        have hlt : k - 2 < k := by omega
        rw [ha_step k hk2, hb_step k hk2, ih (k - 2) hlt]
        ring
  show P15439488932743211341.a n = P13166064916328592741.a n
  exact key n
