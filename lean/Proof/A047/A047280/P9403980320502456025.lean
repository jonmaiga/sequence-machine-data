import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[lcm(3, n)]+2*(n+1)` -/
theorem A047280.P9403980320502456025.correct : A047280.P9403980320502456025.Spec := by
  classical
  intro n
  have hf : ∀ j, P9403980320502456025.f1 j = Nat.lcm 3 j := by
    intro j
    simp [P9403980320502456025.f1]
  have hiff : ∀ x : ℕ, (∀ j, P9403980320502456025.f1 j ≠ x) ↔ x % 3 ≠ 0 := by
    intro x
    constructor
    · intro hx hmod
      apply hx x
      have h3dvd : 3 ∣ x := ⟨x / 3, by omega⟩
      have hlcm : Nat.lcm 3 x = x :=
        Nat.dvd_antisymm (Nat.lcm_dvd h3dvd dvd_rfl) (Nat.dvd_lcm_right 3 x)
      simp [hf x, hlcm]
    · intro hx j hj
      rw [hf j] at hj
      have hdvd : 3 ∣ x := by
        rw [← hj]
        exact Nat.dvd_lcm_left 3 j
      obtain ⟨k, hk⟩ := hdvd
      omega
  have hcount : ∀ m : ℕ, Nat.count (fun x : ℕ => ∀ j, P9403980320502456025.f1 j ≠ x) m = m - (m + 2) / 3 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      by_cases hm : m % 3 = 0
      · have hp : ¬ (∀ j, P9403980320502456025.f1 j ≠ m) :=
          fun h => (hiff m).mp h hm
        rw [if_neg hp]
        omega
      · have hp : ∀ j, P9403980320502456025.f1 j ≠ m := (hiff m).mpr hm
        rw [if_pos hp]
        omega
  have hp_g : ∀ j, P9403980320502456025.f1 j ≠ (n + 1 + n / 2) :=
    (hiff _).mpr (by omega)
  have hcount_g : Nat.count (fun x : ℕ => ∀ j, P9403980320502456025.f1 j ≠ x) (n + 1 + n / 2) = n := by
    rw [hcount]
    omega
  have hnth : Nat.nth (fun x : ℕ => ∀ j, P9403980320502456025.f1 j ≠ x) n = n + 1 + n / 2 := by
    have h := Nat.nth_count (p := fun x : ℕ => ∀ j, P9403980320502456025.f1 j ≠ x) hp_g
    rw [hcount_g] at h
    exact h
  have ha : P9403980320502456025.a n = n + 1 + n / 2 + 2 * (n + 1) := by
    simp only [P9403980320502456025.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    rw [hnth]
  have hAeq : ∀ k : ℕ, A047280 (k + 1) = A047280.P12146941231578351570.a k := by
    intro k
    simp [A047280]
  have hA : ∀ m : ℕ, A047280 (m + 1) = ((3 * m + 3 + m / 2 : ℕ) : ℤ) := by
    intro m
    induction m with
    | zero =>
      have h0 : A047280.P12146941231578351570.a 0 = 3 := by
        have h := SequenceMachineLib.rec_of_lt [(3 : ℤ)] (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 5) (n := 0) (by simp)
        simpa [A047280.P12146941231578351570.a] using h
      rw [hAeq 0, h0]
      norm_num
    | succ m ih =>
      have ih' : A047280.P12146941231578351570.a m = ((3 * m + 3 + m / 2 : ℕ) : ℤ) := by
        rw [hAeq m] at ih
        exact ih
      have hrec : A047280.P12146941231578351570.a (m + 1) =
          (7 * ((m + 1) + 1) : ℤ) - A047280.P12146941231578351570.a m - 5 := by
        have h := SequenceMachineLib.rec_of_le [(3 : ℤ)] (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 5) (n := m + 1) (by simp)
        simp only [A047280.P12146941231578351570.a]
        rw [h]
        simp
      rw [hAeq (m + 1), hrec, ih']
      omega
  rw [ha, hA n]
  omega
