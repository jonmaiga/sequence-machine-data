import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[comp[lcm(4, n)]+n]` -/
theorem A047293.P16319931127088927397.correct : A047293.P16319931127088927397.Spec := by
  intro n
  classical
  obtain ⟨q, s, hs, rfl⟩ : ∃ q s, s < 4 ∧ n = 4 * q + s :=
    ⟨n / 4, n % 4, Nat.mod_lt n (show 0 < 4 by norm_num), by omega⟩
  have hf2 : ∀ j : ℕ, P16319931127088927397.f2 j = Nat.lcm 4 j := by
    intro j
    simp only [P16319931127088927397.f2, SequenceMachineLib.memo_apply]
  have hp2_iff : ∀ x : ℕ, (∀ j, P16319931127088927397.f2 j ≠ x) ↔ x % 4 ≠ 0 := by
    intro x
    constructor
    · intro h hx
      apply h x
      rw [hf2]
      apply Nat.dvd_antisymm
      · apply Nat.lcm_dvd
        · exact Nat.dvd_of_mod_eq_zero hx
        · exact dvd_refl x
      · exact Nat.dvd_lcm_right 4 x
    · intro hx j hj
      rw [hf2 j] at hj
      have hdvd : 4 ∣ Nat.lcm 4 j := Nat.dvd_lcm_left 4 j
      rw [hj] at hdvd
      obtain ⟨k, hk⟩ := hdvd
      omega
  have hcount2 : ∀ m : ℕ,
      Nat.count (fun x => ∀ j, P16319931127088927397.f2 j ≠ x) m = m - (m + 3) / 4 := by
    intro m
    induction m with
    | zero => simp
    | succ m IH =>
      rw [Nat.count_succ, IH]
      by_cases hm : m % 4 = 0
      · have hpm : ¬ ∀ j, P16319931127088927397.f2 j ≠ m :=
          fun hp => (hp2_iff m).mp hp hm
        rw [if_neg hpm]
        omega
      · have hpm : ∀ j, P16319931127088927397.f2 j ≠ m := (hp2_iff m).mpr hm
        rw [if_pos hpm]
        omega
  have hnth2 : ∀ k : ℕ, Nat.nth (fun x => ∀ j, P16319931127088927397.f2 j ≠ x) k =
      k + 1 + k / 3 := by
    intro k
    have hpC : ∀ j, P16319931127088927397.f2 j ≠ k + 1 + k / 3 :=
      (hp2_iff _).mpr (by omega)
    have hcountC : Nat.count (fun x => ∀ j, P16319931127088927397.f2 j ≠ x)
        (k + 1 + k / 3) = k := by
      rw [hcount2]
      omega
    have h := Nat.nth_count (p := fun x => ∀ j, P16319931127088927397.f2 j ≠ x) hpC
    rw [hcountC] at h
    exact h
  have hf1 : ∀ j : ℕ, P16319931127088927397.f1 j = 7 * (j / 3) + 2 * (j % 3) + 1 := by
    intro j
    have h1 : P16319931127088927397.f1 j =
        Nat.nth (fun x => ∀ j', P16319931127088927397.f2 j' ≠ x) j + j := by
      simp only [P16319931127088927397.f1, SequenceMachineLib.memo_apply,
        SequenceMachineLib.nth_eq]
    rw [h1, hnth2 j]
    omega
  have hp1_iff : ∀ x : ℕ, (∀ j, P16319931127088927397.f1 j ≠ x) ↔
      x % 7 = 0 ∨ x % 7 = 2 ∨ x % 7 = 4 ∨ x % 7 = 6 := by
    intro x
    constructor
    · intro h
      by_contra hcon
      push_neg at hcon
      have hr : x % 7 = 1 ∨ x % 7 = 3 ∨ x % 7 = 5 := by
        have hx7 : x % 7 < 7 := Nat.mod_lt x (show 0 < 7 by norm_num)
        omega
      rcases hr with hr | hr | hr
      · apply h (3 * (x / 7))
        rw [hf1]
        have hdiv : (3 * (x / 7)) / 3 = x / 7 := by omega
        have hmod : (3 * (x / 7)) % 3 = 0 := by omega
        rw [hdiv, hmod]
        omega
      · apply h (3 * (x / 7) + 1)
        rw [hf1]
        have hdiv : (3 * (x / 7) + 1) / 3 = x / 7 := by omega
        have hmod : (3 * (x / 7) + 1) % 3 = 1 := by omega
        rw [hdiv, hmod]
        omega
      · apply h (3 * (x / 7) + 2)
        rw [hf1]
        have hdiv : (3 * (x / 7) + 2) / 3 = x / 7 := by omega
        have hmod : (3 * (x / 7) + 2) % 3 = 2 := by omega
        rw [hdiv, hmod]
        omega
    · intro hx j hj
      have hmodj : P16319931127088927397.f1 j % 7 = 1 ∨
          P16319931127088927397.f1 j % 7 = 3 ∨ P16319931127088927397.f1 j % 7 = 5 := by
        rw [hf1 j]
        have hj3 : j % 3 < 3 := Nat.mod_lt j (show 0 < 3 by norm_num)
        omega
      rw [hj] at hmodj
      omega
  have hcount1 : ∀ m : ℕ,
      Nat.count (fun x => ∀ j, P16319931127088927397.f1 j ≠ x) m =
        4 * (m / 7) + ((m % 7) + 1) / 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m IH =>
      rw [Nat.count_succ, IH]
      by_cases hP : ∀ j, P16319931127088927397.f1 j ≠ m
      · rw [if_pos hP]
        have hm := (hp1_iff m).mp hP
        omega
      · rw [if_neg hP]
        have hm : ¬ (m % 7 = 0 ∨ m % 7 = 2 ∨ m % 7 = 4 ∨ m % 7 = 6) := by
          intro hh
          exact hP ((hp1_iff m).mpr hh)
        have hm7 : m % 7 < 7 := Nat.mod_lt m (show 0 < 7 by norm_num)
        omega
  have hpC : ∀ j, P16319931127088927397.f1 j ≠ 7 * q + 2 * s :=
    (hp1_iff _).mpr (by omega)
  have hcountC : Nat.count (fun x => ∀ j, P16319931127088927397.f1 j ≠ x)
      (7 * q + 2 * s) = 4 * q + s := by
    rw [hcount1]
    omega
  have ha_eq : ∀ k : ℕ, P16319931127088927397.a k =
      Nat.nth (fun x => ∀ j, P16319931127088927397.f1 j ≠ x) k := by
    intro k
    simp only [P16319931127088927397.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
  have hnth : Nat.nth (fun x => ∀ j, P16319931127088927397.f1 j ≠ x) (4 * q + s) =
      7 * q + 2 * s := by
    have h := Nat.nth_count (p := fun x => ∀ j, P16319931127088927397.f1 j ≠ x) hpC
    rw [hcountC] at h
    exact h
  rw [ha_eq (4 * q + s), hnth]
  show ((7 * q + 2 * s : ℕ) : ℤ) =
    ⌊(⌈(7 * ((4 * q + s : ℕ) : ℚ) + 2) / 2⌉ : ℚ) / 2⌋
  interval_cases s
  · have hceil : ⌈(7 * ((4 * q + 0 : ℕ) : ℚ) + 2) / 2⌉ = 14 * (q : ℤ) + 1 := by
      rw [Int.ceil_eq_iff]
      push_cast
      constructor <;> linarith
    have hfloor : ⌊(((14 * (q : ℤ) + 1 : ℤ) : ℚ) / 2)⌋ = 7 * (q : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    rw [hceil, hfloor]
    push_cast; ring
  · have hceil : ⌈(7 * ((4 * q + 1 : ℕ) : ℚ) + 2) / 2⌉ = 14 * (q : ℤ) + 5 := by
      rw [Int.ceil_eq_iff]
      push_cast
      constructor <;> linarith
    have hfloor : ⌊(((14 * (q : ℤ) + 5 : ℤ) : ℚ) / 2)⌋ = 7 * (q : ℤ) + 2 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    rw [hceil, hfloor]
    push_cast; ring
  · have hceil : ⌈(7 * ((4 * q + 2 : ℕ) : ℚ) + 2) / 2⌉ = 14 * (q : ℤ) + 8 := by
      rw [Int.ceil_eq_iff]
      push_cast
      constructor <;> linarith
    have hfloor : ⌊(((14 * (q : ℤ) + 8 : ℤ) : ℚ) / 2)⌋ = 7 * (q : ℤ) + 4 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    rw [hceil, hfloor]
    push_cast; ring
  · have hceil : ⌈(7 * ((4 * q + 3 : ℕ) : ℚ) + 2) / 2⌉ = 14 * (q : ℤ) + 12 := by
      rw [Int.ceil_eq_iff]
      push_cast
      constructor <;> linarith
    have hfloor : ⌊(((14 * (q : ℤ) + 12 : ℤ) : ℚ) / 2)⌋ = 7 * (q : ℤ) + 6 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    rw [hceil, hfloor]
    push_cast; ring
