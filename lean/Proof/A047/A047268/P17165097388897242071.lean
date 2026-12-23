import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `Δ[n²]-∑[n]%3` -/
theorem A047268.P17165097388897242071.correct : A047268.P17165097388897242071.Spec := by
  intro n
  have hlen : ([1, 2, 5, 7] : List ℤ).length = 4 := rfl
  have hs0 : A047268.P1846918975062122750.a 0 = 1 :=
    SequenceMachineLib.rec_of_lt ([1, 2, 5, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by omega)
  have hs1 : A047268.P1846918975062122750.a 1 = 2 :=
    SequenceMachineLib.rec_of_lt ([1, 2, 5, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by omega)
  have hs2 : A047268.P1846918975062122750.a 2 = 5 :=
    SequenceMachineLib.rec_of_lt ([1, 2, 5, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by omega)
  have hs3 : A047268.P1846918975062122750.a 3 = 7 :=
    SequenceMachineLib.rec_of_lt ([1, 2, 5, 7] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by omega)
  have hmod : ∀ k, (∑ j ∈ Finset.range (k + 1), j) % 3 = if k % 3 = 1 then 1 else 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, Nat.add_mod, ih]
      have hk : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
      rcases hk with hk | hk | hk
      · have h1 : (k + 1) % 3 = 1 := by omega
        simp [hk, h1]
      · have h1 : (k + 1) % 3 = 2 := by omega
        simp [hk, h1]
      · have h1 : (k + 1) % 3 = 0 := by omega
        simp [hk, h1]
  have hb : ∀ k, P17165097388897242071.a k = (2 * (k : ℤ) + 1) - (((∑ j ∈ Finset.range (k + 1), j) % 3 : ℕ) : ℤ) := by
    intro k
    simp only [P17165097388897242071.a, P17165097388897242071.f1, P17165097388897242071.f2, SequenceMachineLib.memo_apply]
    push_cast
    ring
  have hA : ∀ k, A047268 (k + 1) = A047268.P1846918975062122750.a k := by
    intro k
    simp only [A047268, Nat.add_sub_cancel]
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    by_cases hn : n < 4
    · interval_cases n <;> norm_num [hb, hA, hs0, hs1, hs2, hs3, hmod]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
      have hexp : A047268.P1846918975062122750.a (m + 4) = A047268.P1846918975062122750.a (m + 3) + A047268.P1846918975062122750.a (m + 1) - A047268.P1846918975062122750.a m := by
        simp only [A047268.P1846918975062122750.a]
        rw [SequenceMachineLib.rec_of_le _ _ (by omega)]
        have e1 : m + 4 - 1 = m + 3 := by omega
        have e2 : m + 4 - 3 = m + 1 := by omega
        have e3 : m + 4 - 4 = m := by omega
        simp [e1, e2, e3, show m + 3 < m + 4 from by omega, show m + 1 < m + 4 from by omega, show m < m + 4 from by omega]
      have hIH3 : A047268.P1846918975062122750.a (m + 3) = P17165097388897242071.a (m + 3) := by
        have h := IH (m + 3) (by omega)
        rw [hA (m + 3)] at h
        exact h.symm
      have hIH1 : A047268.P1846918975062122750.a (m + 1) = P17165097388897242071.a (m + 1) := by
        have h := IH (m + 1) (by omega)
        rw [hA (m + 1)] at h
        exact h.symm
      have hIH0 : A047268.P1846918975062122750.a m = P17165097388897242071.a m := by
        have h := IH m (by omega)
        rw [hA m] at h
        exact h.symm
      rw [hb (m + 4), hA (m + 4), hexp, hIH3, hIH1, hIH0, hb (m + 3), hb (m + 1), hb m, hmod (m + 4), hmod (m + 3), hmod (m + 1), hmod m]
      have hm : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
      rcases hm with hm | hm | hm
      · have e4 : (m + 4) % 3 = 1 := by omega
        have e3 : (m + 3) % 3 ≠ 1 := by omega
        have e1 : (m + 1) % 3 = 1 := by omega
        have e0 : m % 3 ≠ 1 := by omega
        simp [e4, e3, e1, e0] <;> push_cast <;> ring
      · have e4 : (m + 4) % 3 ≠ 1 := by omega
        have e3 : (m + 3) % 3 = 1 := by omega
        have e1 : (m + 1) % 3 ≠ 1 := by omega
        have e0 : m % 3 = 1 := by omega
        simp [e4, e3, e1, e0] <;> push_cast <;> ring
      · have e4 : (m + 4) % 3 ≠ 1 := by omega
        have e3 : (m + 3) % 3 ≠ 1 := by omega
        have e1 : (m + 1) % 3 ≠ 1 := by omega
        have e0 : m % 3 ≠ 1 := by omega
        simp [e4, e3, e1, e0] <;> push_cast <;> ring
