import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `fp[floor(3*(n+1)/5)]` -/
theorem A047206.P2215944831072686763.correct : A047206.P2215944831072686763.Spec := by
  intro n
  set k := (5 * (n + 1) + 2) / 3 - 1 with hk
  have hf1 : ∀ j : ℕ, P2215944831072686763.f1 j = ⌊(3 * (j + 1) : ℚ) / 5⌋ := by
    intro j
    simp [P2215944831072686763.f1]
  have hiff : ∀ j : ℕ, ((n : ℤ) < P2215944831072686763.f1 j) ↔ 5 * (n + 1) ≤ 3 * (j + 1) := by
    intro j
    rw [hf1 j]
    constructor
    · intro h
      have hle : (n : ℤ) + 1 ≤ ⌊(3 * (j + 1) : ℚ) / 5⌋ := by omega
      rw [Int.le_floor] at hle
      have h' : ((5 * (n + 1) : ℕ) : ℚ) ≤ ((3 * (j + 1) : ℕ) : ℚ) := by
        push_cast
        push_cast at hle
        linarith
      exact_mod_cast h'
    · intro h
      have hcast : ((5 * (n + 1) : ℕ) : ℚ) ≤ ((3 * (j + 1) : ℕ) : ℚ) := by exact_mod_cast h
      have hle : (((n : ℤ) + 1 : ℤ) : ℚ) ≤ (3 * (j + 1) : ℚ) / 5 := by
        push_cast
        push_cast at hcast
        linarith
      have hfloor : (n : ℤ) + 1 ≤ ⌊(3 * (j + 1) : ℚ) / 5⌋ := Int.le_floor.mpr hle
      omega
  have hp_k : (n : ℤ) < P2215944831072686763.f1 k := by
    rw [hiff k]
    omega
  have hp_min : ∀ j : ℕ, j < k → ¬ ((n : ℤ) < P2215944831072686763.f1 j) := by
    intro j hj hp
    rw [hiff j] at hp
    omega
  have hcount_zero : ∀ m : ℕ, (∀ j, j < m → ¬ ((n : ℤ) < P2215944831072686763.f1 j)) →
      Nat.count (fun j => (n : ℤ) < P2215944831072686763.f1 j) m = 0 := by
    intro m
    induction m with
    | zero =>
        intro _
        simp
    | succ m ih =>
        intro h
        have hm : ¬ ((n : ℤ) < P2215944831072686763.f1 m) := h m (by omega)
        have ih' := ih (fun j hj => h j (by omega))
        simp [Nat.count_succ, ih', hm]
  have hcount : Nat.count (fun j => (n : ℤ) < P2215944831072686763.f1 j) k = 0 :=
    hcount_zero _ hp_min
  have hnth : Nat.nth (fun j => (n : ℤ) < P2215944831072686763.f1 j) 0 = k := by
    have h := Nat.nth_count (p := fun j => (n : ℤ) < P2215944831072686763.f1 j) hp_k
    rw [hcount] at h
    exact h
  have ha_eq : P2215944831072686763.a n = k := by
    simp only [P2215944831072686763.a, SequenceMachineLib.memo_apply]
    rw [SequenceMachineLib.nth_eq]
    exact hnth
  have hB : ∀ m : ℕ, A047206.P5264832210253127635.a m =
      (((5 * (m + 1) + 2) / 3 - 1 : ℕ) : ℤ) := by
    intro m
    refine Nat.strong_induction_on m ?_
    intro m ih
    by_cases hm : m < 4
    · interval_cases m <;> norm_num [A047206.P5264832210253127635.a, SequenceMachineLib.rec_of_lt]
    · have hm4 : 4 ≤ m := by omega
      obtain ⟨t, rfl⟩ : ∃ t, m = t + 4 := ⟨m - 4, by omega⟩
      have hrec : A047206.P5264832210253127635.a (t + 4) =
          A047206.P5264832210253127635.a (t + 3) + A047206.P5264832210253127635.a (t + 1) -
            A047206.P5264832210253127635.a t := by
        have hlen : ([1, 3, 4, 6] : List ℤ).length ≤ t + 4 := by
          simp only [List.length_cons, List.length_nil]
          omega
        have h := SequenceMachineLib.rec_of_le ([1, 3, 4, 6] : List ℤ)
          (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := t + 4) hlen
        have e1 : t + 4 - 1 = t + 3 := by omega
        have e3 : t + 4 - 3 = t + 1 := by omega
        have e4 : t + 4 - 4 = t := by omega
        have h1 : t + 3 < t + 4 := by omega
        have h3 : t + 1 < t + 4 := by omega
        have h4 : t < t + 4 := by omega
        simpa [A047206.P5264832210253127635.a, e1, e3, e4, h1, h3, h4] using h
      rw [hrec, ih (t + 3) (by omega), ih (t + 1) (by omega), ih t (by omega)]
      obtain ⟨q, s, hs, rfl⟩ : ∃ q s, s < 3 ∧ t = 3 * q + s :=
        ⟨t / 3, t % 3, by omega, by omega⟩
      interval_cases s <;> omega
  have hR : A047206 (n + 1) = A047206.P5264832210253127635.a n := by
    simp [A047206]
  rw [ha_eq, hR, hB n, hk]
