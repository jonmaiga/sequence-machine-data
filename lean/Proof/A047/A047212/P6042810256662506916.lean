import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `fp[round(3*(n+1)/5)]` -/
theorem A047212.P6042810256662506916.correct : A047212.P6042810256662506916.Spec := by
  intro n
  have key : ∀ m : ℕ, (((5 * m + 2) / 3 : ℕ) : ℤ) = A047212 (m + 1) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      have ih' : ∀ k : ℕ, k < m → (((5 * k + 2) / 3 : ℕ) : ℤ) =
          A047212.P2417433116165128359.a k := by
        intro k hk
        simpa [A047212] using ih k hk
      have hrhs : A047212 (m + 1) = A047212.P2417433116165128359.a m := by
        simp [A047212]
      rw [hrhs]
      have hseed0 : A047212.P2417433116165128359.a 0 = 0 := by
        have h := SequenceMachineLib.rec_of_lt ([0, 2, 4, 5] : List ℤ)
          (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by norm_num)
        simpa [A047212.P2417433116165128359.a] using h
      have hseed1 : A047212.P2417433116165128359.a 1 = 2 := by
        have h := SequenceMachineLib.rec_of_lt ([0, 2, 4, 5] : List ℤ)
          (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by norm_num)
        simpa [A047212.P2417433116165128359.a] using h
      have hseed2 : A047212.P2417433116165128359.a 2 = 4 := by
        have h := SequenceMachineLib.rec_of_lt ([0, 2, 4, 5] : List ℤ)
          (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by norm_num)
        simpa [A047212.P2417433116165128359.a] using h
      have hseed3 : A047212.P2417433116165128359.a 3 = 5 := by
        have h := SequenceMachineLib.rec_of_lt ([0, 2, 4, 5] : List ℤ)
          (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by norm_num)
        simpa [A047212.P2417433116165128359.a] using h
      by_cases hm : m < 4
      · interval_cases m <;> norm_num [hseed0, hseed1, hseed2, hseed3]
      · have hlen : ([0, 2, 4, 5] : List ℤ).length ≤ m := by
          simp
          omega
        have hstep := SequenceMachineLib.rec_of_le ([0, 2, 4, 5] : List ℤ)
          (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) hlen
        have e1 : m - 1 < m := by omega
        have e2 : m - 3 < m := by omega
        have e3 : m - 4 < m := by omega
        have hrecm : A047212.P2417433116165128359.a m =
            A047212.P2417433116165128359.a (m - 1) +
            A047212.P2417433116165128359.a (m - 3) -
            A047212.P2417433116165128359.a (m - 4) := by
          simpa [A047212.P2417433116165128359.a, e1, e2, e3] using hstep
        rw [hrecm, ← ih' (m - 1) (by omega), ← ih' (m - 3) (by omega),
          ← ih' (m - 4) (by omega)]
        have hnat : (5 * m + 2) / 3 + (5 * (m - 4) + 2) / 3 =
            (5 * (m - 1) + 2) / 3 + (5 * (m - 3) + 2) / 3 := by
          obtain ⟨k, rfl⟩ : ∃ k, m = k + 4 := ⟨m - 4, by omega⟩
          obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 3 ∧ k = 3 * q + r :=
            ⟨k / 3, k % 3, Nat.mod_lt k (by norm_num), by omega⟩
          interval_cases r <;> omega
        have hcast : (((5 * m + 2) / 3 : ℕ) : ℤ) +
            (((5 * (m - 4) + 2) / 3 : ℕ) : ℤ) =
            (((5 * (m - 1) + 2) / 3 : ℕ) : ℤ) +
            (((5 * (m - 3) + 2) / 3 : ℕ) : ℤ) := by
          exact_mod_cast hnat
        linarith [hcast]
  have hf : ∀ j : ℕ, P6042810256662506916.f1 j =
      (((6 * j + 11) / 10 : ℕ) : ℤ) := by
    intro j
    have h1 : ((6 * j + 11) / 10) * 10 ≤ 6 * j + 11 := by omega
    have h2 : 6 * j + 11 < (((6 * j + 11) / 10) + 1) * 10 := by omega
    have h1q : (((6 * j + 11) / 10 : ℕ) : ℚ) * 10 ≤
        (((6 * j + 11) : ℕ) : ℚ) := by exact_mod_cast h1
    have h2q : (((6 * j + 11) : ℕ) : ℚ) <
        ((((6 * j + 11) / 10 : ℕ) : ℚ) + 1) * 10 := by exact_mod_cast h2
    push_cast at h1q h2q
    simp only [P6042810256662506916.f1, SequenceMachineLib.memo_apply]
    unfold SequenceMachineLib.roundAway
    split_ifs with hnn
    · rw [Int.floor_eq_iff]
      simp only [Int.cast_natCast]
      constructor <;> linarith
    · exfalso
      apply hnn
      positivity
  have hp : (n : ℤ) < P6042810256662506916.f1 ((5 * n + 2) / 3) := by
    rw [hf]
    exact_mod_cast (show n < (6 * ((5 * n + 2) / 3) + 11) / 10 by omega)
  have hmin : ∀ j : ℕ, j < (5 * n + 2) / 3 →
      ¬ (n : ℤ) < P6042810256662506916.f1 j := by
    intro j hj hlt
    rw [hf j] at hlt
    have hlt' : n < (6 * j + 11) / 10 := by exact_mod_cast hlt
    omega
  have hcount_gen : ∀ t : ℕ,
      (∀ j : ℕ, j < t → ¬ (n : ℤ) < P6042810256662506916.f1 j) →
      Nat.count (fun j => (n : ℤ) < P6042810256662506916.f1 j) t = 0 := by
    intro t
    induction t with
    | zero =>
      intro _
      simp
    | succ t ih =>
      intro ht
      rw [Nat.count_succ, ih (fun j hj => ht j (by omega))]
      simp [ht t (by omega)]
  have hcount : Nat.count (fun j => (n : ℤ) < P6042810256662506916.f1 j)
      ((5 * n + 2) / 3) = 0 := hcount_gen _ hmin
  have hnth : Nat.nth (fun j => (n : ℤ) < P6042810256662506916.f1 j) 0 =
      (5 * n + 2) / 3 := by
    have h : Nat.nth (fun j => (n : ℤ) < P6042810256662506916.f1 j)
        (Nat.count (fun j => (n : ℤ) < P6042810256662506916.f1 j)
          ((5 * n + 2) / 3)) = (5 * n + 2) / 3 :=
      Nat.nth_count hp
    rw [hcount] at h
    exact h
  have ha : P6042810256662506916.a n = (5 * n + 2) / 3 := by
    simp only [P6042810256662506916.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
    exact hnth
  rw [ha]
  exact key n
