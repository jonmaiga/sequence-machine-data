import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `xor(1, 3*n)-1` -/
theorem A047225.P11205513559908087373.correct : A047225.P11205513559908087373.Spec := by
  intro n
  have hb0 : P18263311134364995427.a 0 = 0 := by
    simpa [P18263311134364995427.a] using
      (SequenceMachineLib.rec_of_lt [0, 1] (fun n a => a (n - 2) + 6) (n := 0) (by decide))
  have hb1 : P18263311134364995427.a 1 = 1 := by
    simpa [P18263311134364995427.a] using
      (SequenceMachineLib.rec_of_lt [0, 1] (fun n a => a (n - 2) + 6) (n := 1) (by decide))
  have hrec : ∀ m, 2 ≤ m →
      P18263311134364995427.a m = P18263311134364995427.a (m - 2) + 6 := by
    intro m hm
    have hlt : m - 2 < m := by omega
    simpa [P18263311134364995427.a, hlt] using
      (SequenceMachineLib.rec_of_le [0, 1] (fun n a => a (n - 2) + 6) (n := m)
        (by simpa using hm))
  have hclosed : ∀ k, P18263311134364995427.a (2 * k) = 6 * k ∧
      P18263311134364995427.a (2 * k + 1) = 6 * k + 1 := by
    intro k
    induction k with
    | zero => exact ⟨by simpa using hb0, by simpa using hb1⟩
    | succ k ih =>
      obtain ⟨ih0, ih1⟩ := ih
      show P18263311134364995427.a (2 * (k + 1)) = 6 * (k + 1) ∧
        P18263311134364995427.a (2 * (k + 1) + 1) = 6 * (k + 1) + 1
      constructor
      · have h := hrec (2 * (k + 1)) (by omega)
        have he : 2 * (k + 1) - 2 = 2 * k := by omega
        rw [he, ih0] at h
        rw [h]
        ring
      · have h := hrec (2 * (k + 1) + 1) (by omega)
        have he : 2 * (k + 1) + 1 - 2 = 2 * k + 1 := by omega
        rw [he, ih1] at h
        rw [h]
        ring
  have hn1 : n + 1 - 1 = n := by omega
  simp only [P11205513559908087373.a, A047225, SequenceMachineLib.memo_apply, hn1]
  obtain ⟨k, hk | hk⟩ : ∃ k, n = 2 * k ∨ n = 2 * k + 1 := ⟨n / 2, by omega⟩
  · have hev : Even (3 * n) := ⟨3 * k, by omega⟩
    have hx : Nat.xor 1 (3 * n) = 3 * n + 1 := by
      simpa [Nat.xor_comm] using
        (Nat.xor_one_of_even hev : Nat.xor (3 * n) 1 = 3 * n + 1)
    have hb := (hclosed k).1
    rw [hx, hk, hb]
    push_cast
    ring
  · have hodd : Odd (3 * n) := ⟨3 * k + 1, by omega⟩
    have hx : Nat.xor 1 (3 * n) = 3 * n - 1 := by
      simpa [Nat.xor_comm] using
        (Nat.xor_one_of_odd hodd : Nat.xor (3 * n) 1 = 3 * n - 1)
    have hb := (hclosed k).2
    have h3 : 3 * n - 1 = 6 * k + 2 := by omega
    rw [hx, h3, hk, hb]
    push_cast
    ring
