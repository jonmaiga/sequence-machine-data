import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `lt[(2*n+1)%7+n-2, n+3]` -/
theorem A047367.P12330411514153448193.correct : A047367.P12330411514153448193.Spec := by
  intro n
  have hnth_congr : ∀ (p q : ℕ → Prop) [DecidablePred p] [DecidablePred q],
      (∀ j, p j ↔ q j) → ∀ k, Nat.nth p k = Nat.nth q k := by
    intro p q ip iq h k
    have hpq : p = q := funext fun j => propext (h j)
    subst hpq
    have hinst : ip = iq := Subsingleton.elim ip iq
    subst hinst
    rfl
  have hiff : ∀ j : ℕ, (P12330411514153448193.f1 j <
      (P12330411514153448193.f2 j : ℤ)) ↔ (2 * j + 1) % 7 < 5 := by
    intro j
    have h7 : (2 * j + 1) % 7 < 7 := Nat.mod_lt _ (by norm_num)
    simp only [P12330411514153448193.f1, P12330411514153448193.f2,
      SequenceMachineLib.memo_apply, Nat.cast_add]
    constructor
    · intro h
      omega
    · intro h
      have hc : (((2 * j + 1) % 7 : ℕ) : ℤ) < 5 := by exact_mod_cast h
      omega
  have hper : ∀ q s : ℕ, ((2 * (7 * q + s) + 1) % 7 < 5) ↔
      ((2 * s + 1) % 7 < 5) := by
    intro q s
    have hmod : (2 * (7 * q + s) + 1) % 7 = (2 * s + 1) % 7 := by omega
    rw [hmod]
  have hcount_true : ∀ x : ℕ, (2 * x + 1) % 7 < 5 →
      Nat.count (fun j => (2 * j + 1) % 7 < 5) (x + 1) =
        Nat.count (fun j => (2 * j + 1) % 7 < 5) x + 1 := by
    intro x hx
    rw [Nat.count_succ]
    simp [hx]
  have hcount_false : ∀ x : ℕ, ¬ ((2 * x + 1) % 7 < 5) →
      Nat.count (fun j => (2 * j + 1) % 7 < 5) (x + 1) =
        Nat.count (fun j => (2 * j + 1) % 7 < 5) x := by
    intro x hx
    rw [Nat.count_succ]
    simp [hx]
  have hcount_two : ∀ x : ℕ, (2 * x + 1) % 7 < 5 →
      ¬ ((2 * (x + 1) + 1) % 7 < 5) →
      Nat.count (fun j => (2 * j + 1) % 7 < 5) (x + 2) =
        Nat.count (fun j => (2 * j + 1) % 7 < 5) x + 1 := by
    intro x hx hx1
    rw [show x + 2 = (x + 1) + 1 by omega, hcount_false (x + 1) hx1,
      hcount_true x hx]
  have key : ∀ m : ℕ, ((2 * ((7 * m + 1) / 5) + 1) % 7 < 5) ∧
      Nat.count (fun j => (2 * j + 1) % 7 < 5) ((7 * m + 1) / 5) = m := by
    intro m
    induction m with
    | zero => exact ⟨by norm_num, by simp⟩
    | succ m ih =>
      obtain ⟨ihp, ihc⟩ := ih
      have hrcases : m % 5 = 0 ∨ m % 5 = 1 ∨ m % 5 = 2 ∨ m % 5 = 3 ∨
          m % 5 = 4 := by omega
      rcases hrcases with hr | hr | hr | hr | hr
      · have hm : (7 * m + 1) / 5 = 7 * (m / 5) + 0 := by omega
        have hm1 : (7 * (m + 1) + 1) / 5 = 7 * (m / 5) + 1 := by omega
        rw [hm] at ihc
        simp only [Nat.add_zero] at ihc
        have hp : (2 * (7 * (m / 5)) + 1) % 7 < 5 :=
          (hper (m / 5) 0).mpr (by norm_num)
        constructor
        · rw [hm1]
          exact (hper (m / 5) 1).mpr (by norm_num)
        · rw [hm1, hcount_true _ hp]
          omega
      · have hm : (7 * m + 1) / 5 = 7 * (m / 5) + 1 := by omega
        have hm1 : (7 * (m + 1) + 1) / 5 = 7 * (m / 5) + 3 := by omega
        rw [hm] at ihc
        have hp : (2 * (7 * (m / 5) + 1) + 1) % 7 < 5 :=
          (hper (m / 5) 1).mpr (by norm_num)
        have hpnot : ¬ ((2 * ((7 * (m / 5) + 1) + 1) + 1) % 7 < 5) := by
          intro h
          have h2 := (hper (m / 5) 2).mp h
          norm_num at h2
        constructor
        · rw [hm1]
          exact (hper (m / 5) 3).mpr (by norm_num)
        · rw [hm1, show 7 * (m / 5) + 3 = (7 * (m / 5) + 1) + 2 by omega,
            hcount_two _ hp hpnot]
          omega
      · have hm : (7 * m + 1) / 5 = 7 * (m / 5) + 3 := by omega
        have hm1 : (7 * (m + 1) + 1) / 5 = 7 * (m / 5) + 4 := by omega
        rw [hm] at ihc
        have hp : (2 * (7 * (m / 5) + 3) + 1) % 7 < 5 :=
          (hper (m / 5) 3).mpr (by norm_num)
        constructor
        · rw [hm1]
          exact (hper (m / 5) 4).mpr (by norm_num)
        · rw [hm1, hcount_true _ hp]
          omega
      · have hm : (7 * m + 1) / 5 = 7 * (m / 5) + 4 := by omega
        have hm1 : (7 * (m + 1) + 1) / 5 = 7 * (m / 5) + 5 := by omega
        rw [hm] at ihc
        have hp : (2 * (7 * (m / 5) + 4) + 1) % 7 < 5 :=
          (hper (m / 5) 4).mpr (by norm_num)
        constructor
        · rw [hm1]
          exact (hper (m / 5) 5).mpr (by norm_num)
        · rw [hm1, hcount_true _ hp]
          omega
      · have hm : (7 * m + 1) / 5 = 7 * (m / 5) + 5 := by omega
        have hm1 : (7 * (m + 1) + 1) / 5 = 7 * (m / 5) + 7 := by omega
        rw [hm] at ihc
        have hp : (2 * (7 * (m / 5) + 5) + 1) % 7 < 5 :=
          (hper (m / 5) 5).mpr (by norm_num)
        have hpnot : ¬ ((2 * ((7 * (m / 5) + 5) + 1) + 1) % 7 < 5) := by
          intro h
          have h2 := (hper (m / 5) 6).mp h
          norm_num at h2
        constructor
        · rw [hm1]
          exact (hper (m / 5) 7).mpr (by norm_num)
        · rw [hm1, show 7 * (m / 5) + 7 = (7 * (m / 5) + 5) + 2 by omega,
            hcount_two _ hp hpnot]
          omega
  have hnth : Nat.nth (fun j => (2 * j + 1) % 7 < 5) n = (7 * n + 1) / 5 := by
    have h : Nat.nth (fun j => (2 * j + 1) % 7 < 5)
        (Nat.count (fun j => (2 * j + 1) % 7 < 5) ((7 * n + 1) / 5)) =
        (7 * n + 1) / 5 :=
      Nat.nth_count (key n).1
    rw [(key n).2] at h
    exact h
  have hn_eq : Nat.nth (fun j => P12330411514153448193.f1 j <
        (P12330411514153448193.f2 j : ℤ)) n =
      Nat.nth (fun j => (2 * j + 1) % 7 < 5) n :=
    hnth_congr _ _ hiff n
  have hle_nat : 5 * ((7 * n + 1) / 5) ≤ 7 * n + 1 := by omega
  have hlt_nat : 7 * n + 1 < 5 * (((7 * n + 1) / 5) + 1) := by omega
  have hfloor : ⌊(7 * (n : ℚ) + 1) / 5⌋ = (((7 * n + 1) / 5 : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff]
    simp only [Int.cast_natCast]
    have hle : (5 : ℚ) * (((7 * n + 1) / 5 : ℕ) : ℚ) ≤ 7 * (n : ℚ) + 1 := by
      exact_mod_cast hle_nat
    have hlt : 7 * (n : ℚ) + 1 < 5 * ((((7 * n + 1) / 5 : ℕ) : ℚ) + 1) := by
      exact_mod_cast hlt_nat
    constructor
    · rw [le_div_iff₀ (by norm_num : (0 : ℚ) < 5)]
      linarith
    · rw [div_lt_iff₀ (by norm_num : (0 : ℚ) < 5)]
      linarith
  simp only [P12330411514153448193.a, SequenceMachineLib.memo_apply,
    SequenceMachineLib.nth_eq]
  rw [hn_eq, hnth]
  simp only [A047367, A047367.P229363764808022562.a,
    SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  rw [hfloor]
