import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `and(1, n)+3*n` -/
theorem A047233.P89730052460759855.correct : A047233.P89730052460759855.Spec := by
  intro n
  have hland : ∀ t, Nat.land 1 t = t % 2 := fun t => by simp
  have key : ∀ m, A047233.P16963656262737619274.a m = ((Nat.land 1 m + 3 * m : ℕ) : ℤ) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases hm : m = 0
      · subst hm
        have h0 : A047233.P16963656262737619274.a 0 = 0 := by
          have h := SequenceMachineLib.rec_of_lt ([0] : List ℤ) (fun n a => (6 * (n + 1) : ℤ) - a (n - 1) - 8) (n := 0) (by simp)
          simpa [A047233.P16963656262737619274.a] using h
        rw [h0, hland 0]
        simp
      · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
        have ihk := ih k (by omega)
        have hlt : k < k + 1 := by omega
        have hrec : A047233.P16963656262737619274.a (k + 1) = (6 * ((k + 1) + 1) : ℤ) - A047233.P16963656262737619274.a k - 8 := by
          have h := SequenceMachineLib.rec_of_le ([0] : List ℤ) (fun n a => (6 * (n + 1) : ℤ) - a (n - 1) - 8) (n := k + 1) (by simp)
          simpa [A047233.P16963656262737619274.a, hlt] using h
        rw [hrec, ihk]
        have hmod : k % 2 = 0 ∨ k % 2 = 1 := by
          have hlt2 : k % 2 < 2 := Nat.mod_lt k (by norm_num)
          omega
        rcases hmod with hk | hk
        · have hk1 : (k + 1) % 2 = 1 := by omega
          rw [hland k, hland (k + 1), hk, hk1]
          push_cast
          ring
        · have hk1 : (k + 1) % 2 = 0 := by omega
          rw [hland k, hland (k + 1), hk, hk1]
          push_cast
          ring
  simp only [P89730052460759855.a, SequenceMachineLib.memo_apply, A047233, Nat.add_sub_cancel]
  exact (key n).symm
