import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `fp[floor(2*(n+1)/7)]` -/
theorem A047280.P16751185289408845417.correct : A047280.P16751185289408845417.Spec := by
  intro n
  have hB : ∀ k : ℕ, A047280.P12146941231578351570.a k =
      (((7 * (k + 1) + 1) / 2 - 1 : ℕ) : ℤ) := by
    intro k
    induction k with
    | zero =>
      have h0 : A047280.P12146941231578351570.a 0 = 3 := by
        have h := SequenceMachineLib.rec_of_lt ([3] : List ℤ)
          (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 5) (n := 0) (by simp)
        simpa [A047280.P12146941231578351570.a] using h
      rw [h0]
      norm_num
    | succ k ih =>
      have hlen : ([3] : List ℤ).length ≤ k + 1 := Nat.le_add_left 1 k
      have hstep : A047280.P12146941231578351570.a (k + 1) =
          7 * (((k + 1 : ℕ) : ℤ) + 1) - A047280.P12146941231578351570.a k - 5 := by
        have h := SequenceMachineLib.rec_of_le ([3] : List ℤ)
          (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 5) (n := k + 1) hlen
        have hk : k < k + 1 := by omega
        simp only [A047280.P12146941231578351570.a]
        rw [h]
        simp [hk]
      rw [hstep, ih]
      have hnat : ((7 * ((k + 1) + 1) + 1) / 2 - 1) +
          ((7 * (k + 1) + 1) / 2 - 1) + 5 = 7 * ((k + 1) + 1) := by omega
      have hcast : (((7 * ((k + 1) + 1) + 1) / 2 - 1 : ℕ) : ℤ) +
          (((7 * (k + 1) + 1) / 2 - 1 : ℕ) : ℤ) + 5 =
          7 * (((k + 1 : ℕ) : ℤ) + 1) := by exact_mod_cast hnat
      linarith [hcast]
  have hpred : ∀ j : ℕ,
      ((n : ℤ) < P16751185289408845417.f1 j) ↔
        ((7 * (n + 1) + 1) / 2 - 1 ≤ j) := by
    intro j
    have hf : P16751185289408845417.f1 j =
        ⌊(2 * ((j : ℚ) + 1)) / 7⌋ := by
      simp only [P16751185289408845417.f1, SequenceMachineLib.memo_apply]
    constructor
    · intro h
      rw [hf] at h
      have hle : (n : ℤ) + 1 ≤ ⌊(2 * ((j : ℚ) + 1)) / 7⌋ := by omega
      have hleQ : (n : ℚ) + 1 ≤ (2 * ((j : ℚ) + 1)) / 7 := by
        have h2 := Int.le_floor.mp hle
        push_cast at h2
        exact h2
      have hnat : 7 * (n + 1) ≤ 2 * (j + 1) := by
        have hQ : (7 : ℚ) * ((n : ℚ) + 1) ≤ 2 * ((j : ℚ) + 1) := by linarith
        exact_mod_cast hQ
      omega
    · intro h
      have hnat : 7 * (n + 1) ≤ 2 * (j + 1) := by omega
      have hQ : (7 : ℚ) * ((n : ℚ) + 1) ≤ 2 * ((j : ℚ) + 1) := by
        have h3 : ((7 * (n + 1) : ℕ) : ℚ) ≤ ((2 * (j + 1) : ℕ) : ℚ) := by
          exact_mod_cast hnat
        push_cast at h3
        linarith
      have hleQ : (n : ℚ) + 1 ≤ (2 * ((j : ℚ) + 1)) / 7 := by linarith
      have hle : (n : ℤ) + 1 ≤ ⌊(2 * ((j : ℚ) + 1)) / 7⌋ := by
        rw [Int.le_floor]
        push_cast
        exact hleQ
      rw [hf]
      omega
  have hcount_zero : ∀ m : ℕ,
      (∀ j : ℕ, j < m → ¬ ((n : ℤ) < P16751185289408845417.f1 j)) →
      Nat.count (fun j => (n : ℤ) < P16751185289408845417.f1 j) m = 0 := by
    intro m
    induction m with
    | zero =>
      intro _
      simp
    | succ m ih =>
      intro h
      have hm : ¬ ((n : ℤ) < P16751185289408845417.f1 m) := h m (by omega)
      have ih' := ih (fun j hj => h j (by omega))
      simp [Nat.count_succ, ih', hm]
  have hcount : Nat.count (fun j => (n : ℤ) < P16751185289408845417.f1 j)
      ((7 * (n + 1) + 1) / 2 - 1) = 0 := by
    apply hcount_zero
    intro j hj
    rw [hpred j]
    omega
  have hpm : (n : ℤ) < P16751185289408845417.f1 ((7 * (n + 1) + 1) / 2 - 1) :=
    (hpred _).mpr (Nat.le_refl _)
  have hnth : Nat.nth (fun j => (n : ℤ) < P16751185289408845417.f1 j) 0 =
      ((7 * (n + 1) + 1) / 2 - 1) := by
    have h := Nat.nth_count (p := fun j => (n : ℤ) < P16751185289408845417.f1 j) hpm
    rw [hcount] at h
    exact h
  have hnth0 : SequenceMachineLib.nth
      (fun j => (n : ℤ) < P16751185289408845417.f1 j) 0 =
      ((7 * (n + 1) + 1) / 2 - 1) := by
    rw [SequenceMachineLib.nth_eq]
    exact hnth
  simp only [P16751185289408845417.a, SequenceMachineLib.memo_apply]
  rw [hnth0]
  simp only [A047280, Nat.add_sub_cancel]
  rw [hB n]
