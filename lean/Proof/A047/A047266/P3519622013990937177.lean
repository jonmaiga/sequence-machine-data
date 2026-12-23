import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[2*(n+1)-n%3]` -/
theorem A047266.P3519622013990937177.correct : A047266.P3519622013990937177.Spec := by
  classical
  intro n
  have hf : ∀ j, P3519622013990937177.f1 j =
      (2 * ((j : ℤ) + 1) - ((j % 3 : ℕ) : ℤ)) := by
    intro j
    simp [P3519622013990937177.f1]
  have hiff : ∀ x : ℕ, (∀ j, P3519622013990937177.f1 j ≠ (x : ℤ)) ↔
      x % 6 = 0 ∨ x % 6 = 1 ∨ x % 6 = 5 := by
    intro x
    constructor
    · intro hx
      by_contra hbad
      push Not at hbad
      apply hx (3 * (x / 6) + (x % 6 - 2))
      rw [hf]
      omega
    · intro hx j hj
      rw [hf j] at hj
      omega
  have hcount : ∀ m : ℕ,
      Nat.count (fun x : ℕ => ∀ j, P3519622013990937177.f1 j ≠ (x : ℤ)) m =
        3 * (m / 6) + min (m % 6) 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      by_cases hp : ∀ j, P3519622013990937177.f1 j ≠ (m : ℤ)
      · rw [if_pos hp]
        have hxm := (hiff m).mp hp
        omega
      · rw [if_neg hp]
        have hxm : ¬ (m % 6 = 0 ∨ m % 6 = 1 ∨ m % 6 = 5) :=
          fun h => hp ((hiff m).mpr h)
        omega
  have hp_g : ∀ j, P3519622013990937177.f1 j ≠
      (((6 * (n / 3) + n % 3 + 3 * ((n % 3) / 2) : ℕ)) : ℤ) := by
    apply (hiff _).mpr
    have hr : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases hr with h | h | h <;> rw [h] <;> omega
  have hcount_g : Nat.count
      (fun x : ℕ => ∀ j, P3519622013990937177.f1 j ≠ (x : ℤ))
      (6 * (n / 3) + n % 3 + 3 * ((n % 3) / 2)) = n := by
    rw [hcount]
    have hr : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases hr with h | h | h <;> rw [h] <;> omega
  have hnth : Nat.nth
      (fun x : ℕ => ∀ j, P3519622013990937177.f1 j ≠ (x : ℤ)) n =
      6 * (n / 3) + n % 3 + 3 * ((n % 3) / 2) := by
    have h := Nat.nth_count
      (p := fun x : ℕ => ∀ j, P3519622013990937177.f1 j ≠ (x : ℤ)) hp_g
    rw [hcount_g] at h
    exact h
  have ha : P3519622013990937177.a n =
      6 * (n / 3) + n % 3 + 3 * ((n % 3) / 2) := by
    simp only [P3519622013990937177.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
    exact hnth
  have hb0 : P2940400626504877787.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 5, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by decide)
    simpa [P2940400626504877787.a] using h
  have hb1 : P2940400626504877787.a 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 5, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by decide)
    simpa [P2940400626504877787.a] using h
  have hb2 : P2940400626504877787.a 2 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 5, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by decide)
    simpa [P2940400626504877787.a] using h
  have hb3 : P2940400626504877787.a 3 = 6 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 5, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by decide)
    simpa [P2940400626504877787.a] using h
  have hrec : ∀ m : ℕ, 4 ≤ m →
      P2940400626504877787.a m = P2940400626504877787.a (m - 1) +
        P2940400626504877787.a (m - 3) - P2940400626504877787.a (m - 4) := by
    intro m hm
    have hlen : ([0, 1, 5, 6] : List ℤ).length ≤ m := by simpa using hm
    have h := SequenceMachineLib.rec_of_le ([0, 1, 5, 6] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := m) hlen
    have c1 : m - 1 < m := by omega
    have c2 : m - 3 < m := by omega
    have c3 : m - 4 < m := by omega
    simpa [P2940400626504877787.a, c1, c2, c3] using h
  have hkey : ∀ N m : ℕ, m ≤ N → P2940400626504877787.a m =
      (((6 * (m / 3) + m % 3 + 3 * ((m % 3) / 2) : ℕ)) : ℤ) := by
    intro N
    induction N with
    | zero =>
      intro m hm
      have hm0 : m = 0 := by omega
      subst hm0
      norm_num [hb0]
    | succ N ihN =>
      intro m hm
      by_cases hm4 : m < 4
      · interval_cases m <;> norm_num [hb0, hb1, hb2, hb3]
      · have hmge : 4 ≤ m := by omega
        rw [hrec m hmge, ihN (m - 1) (by omega), ihN (m - 3) (by omega),
          ihN (m - 4) (by omega)]
        omega
  have hRHS : A047266 (n + 1) =
      (((6 * (n / 3) + n % 3 + 3 * ((n % 3) / 2) : ℕ)) : ℤ) := by
    have hb := hkey n n (le_refl n)
    simpa [A047266] using hb
  rw [ha, hRHS]
