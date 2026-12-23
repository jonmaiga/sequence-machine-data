import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `fp[(3*n-n)/5]` -/
theorem A047219.P16333656232443214235.correct : A047219.P16333656232443214235.Spec := by
  intro n
  have hlen : ([1, 3] : List ℕ).length = 2 := rfl
  have hB0 : A047219.P1237294872039489274.a 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 3] : List ℕ)
      (fun n a => a (n - 2) + 5) (n := 0) (by rw [hlen]; decide)
    simpa [A047219.P1237294872039489274.a] using h
  have hB1 : A047219.P1237294872039489274.a 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([1, 3] : List ℕ)
      (fun n a => a (n - 2) + 5) (n := 1) (by rw [hlen]; decide)
    simpa [A047219.P1237294872039489274.a] using h
  have hBstep : ∀ t, A047219.P1237294872039489274.a (t + 2) =
      A047219.P1237294872039489274.a t + 5 := by
    intro t
    have h := SequenceMachineLib.rec_of_le ([1, 3] : List ℕ)
      (fun n a => a (n - 2) + 5) (n := t + 2) (by rw [hlen]; omega)
    simpa [A047219.P1237294872039489274.a] using h
  have hpair : ∀ k, A047219.P1237294872039489274.a k = 5 * k / 2 + 1 ∧
      A047219.P1237294872039489274.a (k + 1) = 5 * (k + 1) / 2 + 1 := by
    intro k
    induction k with
    | zero =>
      constructor
      · simpa using hB0
      · simpa using hB1
    | succ k ih =>
      constructor
      · exact ih.2
      · have hk : k + 1 + 1 = k + 2 := by omega
        rw [hk, hBstep k, ih.1]
        omega
  have hrec : ∀ k, A047219.P1237294872039489274.a k = 5 * k / 2 + 1 :=
    fun k => (hpair k).1
  set m := 5 * n / 2 + 1 with hm
  have hlt : 5 * n < 2 * m := by
    rw [hm]
    omega
  have hps : (n : ℚ) < P16333656232443214235.f1 m := by
    simp only [P16333656232443214235.f1, SequenceMachineLib.memo_apply]
    have hc : ((5 * n : ℕ) : ℚ) < ((2 * m : ℕ) : ℚ) := by exact_mod_cast hlt
    push_cast at hc
    push_cast
    linarith
  have hp_not : ∀ j : ℕ, j < m → ¬ (n : ℚ) < P16333656232443214235.f1 j := by
    intro j hj h
    simp only [P16333656232443214235.f1, SequenceMachineLib.memo_apply] at h
    push_cast at h
    have hleNat : 2 * j ≤ 5 * n := by
      rw [hm] at hj
      omega
    have hc : ((2 * j : ℕ) : ℚ) ≤ ((5 * n : ℕ) : ℚ) := by exact_mod_cast hleNat
    push_cast at hc
    linarith
  have hcount_aux : ∀ k : ℕ, k ≤ m →
      Nat.count (fun j => (n : ℚ) < P16333656232443214235.f1 j) k = 0 := by
    intro k
    induction k with
    | zero =>
      intro _
      rfl
    | succ k ih =>
      intro hk
      rw [Nat.count_succ, ih (by omega)]
      have hknot : ¬ (n : ℚ) < P16333656232443214235.f1 k := hp_not k (by omega)
      simp [hknot]
  have hcount : Nat.count (fun j => (n : ℚ) < P16333656232443214235.f1 j) m = 0 :=
    hcount_aux _ le_rfl
  have hnth : Nat.nth (fun j => (n : ℚ) < P16333656232443214235.f1 j) 0 = m := by
    have h := Nat.nth_count (p := fun j => (n : ℚ) < P16333656232443214235.f1 j) hps
    rw [hcount] at h
    exact h
  unfold P16333656232443214235.a
  unfold A047219
  simp only [SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq, hnth,
    Nat.add_sub_cancel, hrec n, hm]
