import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `fp[floor(2*n/7)]-1` -/
theorem A047280.P8353441274551704693.correct : A047280.P8353441274551704693.Spec := by
  intro n
  have hA : ∀ m : ℕ, A047280.P12146941231578351570.a m =
      (((7 * (m + 1) + 1) / 2 : ℕ) : ℤ) - 1 := by
    intro m
    induction m with
    | zero =>
        have h : SequenceMachineLib.rec [3]
            (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 5) 0 = _ :=
          SequenceMachineLib.rec_of_lt _ _ (by simp)
        have h0 : A047280.P12146941231578351570.a 0 = 3 := by
          simpa [A047280.P12146941231578351570.a] using h
        rw [h0]
        norm_num
    | succ m ih =>
        have h : SequenceMachineLib.rec [3]
            (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 5) (m + 1) = _ :=
          SequenceMachineLib.rec_of_le _ _ (by simp)
        have hsucc : A047280.P12146941231578351570.a (m + 1) =
            7 * ((m : ℤ) + 1 + 1) - A047280.P12146941231578351570.a m - 5 := by
          simpa [A047280.P12146941231578351570.a] using h
        rw [hsucc, ih]
        omega
  set k := (7 * (n + 1) + 1) / 2 with hkdef
  have hk_lb : 7 * (n + 1) ≤ 2 * k := by omega
  have hf1 : ∀ j : ℕ, P8353441274551704693.f1 j = ⌊(2 * (j : ℚ)) / 7⌋ := by
    intro j
    simp [P8353441274551704693.f1]
  have hp_k : (n : ℤ) < P8353441274551704693.f1 k := by
    rw [hf1 k]
    have hle : (n : ℚ) + 1 ≤ (2 * (k : ℚ)) / 7 := by
      have hq : ((7 * (n + 1) : ℕ) : ℚ) ≤ ((2 * k : ℕ) : ℚ) := by
        exact_mod_cast hk_lb
      push_cast at hq
      linarith
    have hfloor : (n : ℤ) + 1 ≤ ⌊(2 * (k : ℚ)) / 7⌋ := by
      apply Int.le_floor.mpr
      push_cast
      exact hle
    omega
  have hp_min : ∀ j : ℕ, j < k → ¬ ((n : ℤ) < P8353441274551704693.f1 j) := by
    intro j hjlt hp
    rw [hf1 j] at hp
    have hfloor : (n : ℤ) + 1 ≤ ⌊(2 * (j : ℚ)) / 7⌋ := by omega
    have hr := Int.le_floor.mp hfloor
    push_cast at hr
    have hle_nat : 7 * (n + 1) ≤ 2 * j := by
      have hq : ((7 * (n + 1) : ℕ) : ℚ) ≤ ((2 * j : ℕ) : ℚ) := by
        push_cast
        linarith
      exact_mod_cast hq
    have hlt_nat : 2 * j < 7 * (n + 1) := by omega
    omega
  have hcount_zero : ∀ m : ℕ, (∀ j, j < m → ¬ ((n : ℤ) < P8353441274551704693.f1 j)) →
      Nat.count (fun j => (n : ℤ) < P8353441274551704693.f1 j) m = 0 := by
    intro m
    induction m with
    | zero =>
        intro _
        simp
    | succ m ih =>
        intro h
        have hm : ¬ ((n : ℤ) < P8353441274551704693.f1 m) := h m (by omega)
        have ih' := ih (fun j hj => h j (by omega))
        simp [Nat.count_succ, ih', hm]
  have hcount : Nat.count (fun j => (n : ℤ) < P8353441274551704693.f1 j) k = 0 :=
    hcount_zero _ hp_min
  have hnth : Nat.nth (fun j => (n : ℤ) < P8353441274551704693.f1 j) 0 = k := by
    have h := Nat.nth_count (p := fun j => (n : ℤ) < P8353441274551704693.f1 j) hp_k
    rw [hcount] at h
    exact h
  have ha_eq : P8353441274551704693.a n = (k : ℤ) - 1 := by
    simp only [P8353441274551704693.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq, hnth]
  rw [ha_eq]
  have hAn := hA n
  rw [← hkdef] at hAn
  have hRhs : A047280 (n + 1) = A047280.P12146941231578351570.a n := by
    simp [A047280]
  rw [hRhs]
  exact hAn.symm
