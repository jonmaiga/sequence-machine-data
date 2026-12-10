import Prog.A028.A0280
import Mathlib.Tactic

open SequenceMachineLib

namespace A028018

theorem P3000566333833015566.correct : P3000566333833015566.Spec := by
  unfold P3000566333833015566.Spec
  have hdiv : ∀ n, (432 : ℤ) ∣ 16 * 11 ^ (n + 3) - 27 * 10 ^ (n + 3) + 12 * 8 ^ (n + 3) - 2 ^ (n + 3) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < 4
      · interval_cases n <;> decide
      · push_neg at hn
        obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
        have hA : (432 : ℤ) ∣ 16 * 11 ^ ((k + 3) + 3) - 27 * 10 ^ ((k + 3) + 3) + 12 * 8 ^ ((k + 3) + 3) - 2 ^ ((k + 3) + 3) := ih (k + 3) (by omega)
        have hB : (432 : ℤ) ∣ 16 * 11 ^ ((k + 3) + 2) - 27 * 10 ^ ((k + 3) + 2) + 12 * 8 ^ ((k + 3) + 2) - 2 ^ ((k + 3) + 2) := ih (k + 2) (by omega)
        have hC : (432 : ℤ) ∣ 16 * 11 ^ ((k + 3) + 1) - 27 * 10 ^ ((k + 3) + 1) + 12 * 8 ^ ((k + 3) + 1) - 2 ^ ((k + 3) + 1) := ih (k + 1) (by omega)
        have hD : (432 : ℤ) ∣ 16 * 11 ^ ((k + 3) + 0) - 27 * 10 ^ ((k + 3) + 0) + 12 * 8 ^ ((k + 3) + 0) - 2 ^ ((k + 3) + 0) := ih k (by omega)
        obtain ⟨a, ha⟩ := hA
        obtain ⟨b, hb⟩ := hB
        obtain ⟨c, hc⟩ := hC
        obtain ⟨d, hd⟩ := hD
        have hid : (16 : ℤ) * 11 ^ ((k + 3) + 4) - 27 * 10 ^ ((k + 3) + 4) + 12 * 8 ^ ((k + 3) + 4) - 2 ^ ((k + 3) + 4) =
            31 * (16 * 11 ^ ((k + 3) + 3) - 27 * 10 ^ ((k + 3) + 3) + 12 * 8 ^ ((k + 3) + 3) - 2 ^ ((k + 3) + 3)) -
            336 * (16 * 11 ^ ((k + 3) + 2) - 27 * 10 ^ ((k + 3) + 2) + 12 * 8 ^ ((k + 3) + 2) - 2 ^ ((k + 3) + 2)) +
            1436 * (16 * 11 ^ ((k + 3) + 1) - 27 * 10 ^ ((k + 3) + 1) + 12 * 8 ^ ((k + 3) + 1) - 2 ^ ((k + 3) + 1)) -
            1760 * (16 * 11 ^ ((k + 3) + 0) - 27 * 10 ^ ((k + 3) + 0) + 12 * 8 ^ ((k + 3) + 0) - 2 ^ ((k + 3) + 0)) := by
          simp only [pow_add]
          ring
        refine ⟨31 * a - 336 * b + 1436 * c - 1760 * d, ?_⟩
        show (16 : ℤ) * 11 ^ ((k + 3) + 4) - 27 * 10 ^ ((k + 3) + 4) + 12 * 8 ^ ((k + 3) + 4) - 2 ^ ((k + 3) + 4) = 432 * (31 * a - 336 * b + 1436 * c - 1760 * d)
        rw [hid, ha, hb, hc, hd]
        ring
  intro n
  obtain ⟨z, hz⟩ := hdiv n
  have hzQ := congrArg (fun t : ℤ => (t : ℚ)) hz
  have ha_eq : P3000566333833015566.a n = (z : ℚ) := by
    unfold P3000566333833015566.a
    simp only [SequenceMachineLib.memo_apply]
    push_cast at hzQ ⊢
    linarith [hzQ]
  have hround : SequenceMachineLib.roundAway (z : ℚ) = z := by
    unfold SequenceMachineLib.roundAway
    by_cases hz0 : 0 ≤ (z : ℚ)
    · rw [if_pos hz0, Int.floor_eq_iff]
      constructor <;> linarith
    · rw [if_neg hz0]
      have hfloor : ⌊-(z : ℚ) + 1 / 2⌋ = -z := by
        rw [Int.floor_eq_iff]
        constructor <;> push_cast <;> linarith
      rw [hfloor, neg_neg]
  show P3000566333833015566.a n = (SequenceMachineLib.roundAway (P3000566333833015566.a n) : ℚ)
  rw [ha_eq, hround]

end A028018
