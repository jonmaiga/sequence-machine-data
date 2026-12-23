import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[or(1, 3*n+1)]` -/
theorem A047229.P3340025991976982587.correct : A047229.P3340025991976982587.Spec := by
  classical
  have hlor1 : ∀ m : ℕ, Nat.lor 1 m = if m % 2 = 1 then m else m + 1 := by
    intro m
    apply Nat.eq_of_testBit_eq
    intro i
    rw [show Nat.lor 1 m = 1 ||| m from rfl, Nat.testBit_lor]
    by_cases hm : m % 2 = 1
    · rw [if_pos hm]
      cases i with
      | zero => simp [Nat.testBit_zero, hm]
      | succ i =>
        simp only [Nat.testBit_succ, show (1 : ℕ) / 2 = 0 from rfl]
        simp
    · rw [if_neg hm]
      have hm0 : m % 2 = 0 := by omega
      cases i with
      | zero =>
        have hm1 : (m + 1) % 2 = 1 := by omega
        simp [Nat.testBit_zero, hm0, hm1]
      | succ i =>
        have hd : (m + 1) / 2 = m / 2 := by omega
        simp only [Nat.testBit_succ, hd, show (1 : ℕ) / 2 = 0 from rfl]
        simp
  have hf1_eq : ∀ j : ℕ, P3340025991976982587.f1 j =
      if j % 2 = 0 then 6 * (j / 2) + 1 else 6 * (j / 2) + 5 := by
    intro j
    simp only [P3340025991976982587.f1, SequenceMachineLib.memo_apply]
    rw [hlor1]
    by_cases hj : j % 2 = 0
    · rw [if_pos hj, if_pos (by omega : (3 * j + 1) % 2 = 1)]
      omega
    · rw [if_neg hj, if_neg (by omega : ¬ (3 * j + 1) % 2 = 1)]
      omega
  have hp_iff : ∀ x : ℕ, (∀ j, P3340025991976982587.f1 j ≠ x) ↔ x % 6 ≠ 1 ∧ x % 6 ≠ 5 := by
    intro x
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · intro hx1
        apply h (2 * (x / 6))
        rw [hf1_eq, if_pos (by omega : (2 * (x / 6)) % 2 = 0)]
        omega
      · intro hx5
        apply h (2 * (x / 6) + 1)
        rw [hf1_eq, if_neg (by omega : ¬ (2 * (x / 6) + 1) % 2 = 0)]
        omega
    · intro hx j heq
      obtain ⟨hx1, hx5⟩ := hx
      rw [hf1_eq] at heq
      by_cases hj : j % 2 = 0
      · rw [if_pos hj] at heq
        omega
      · rw [if_neg hj] at heq
        omega
  have hcount : ∀ m : ℕ, Nat.count (fun x => ∀ j, P3340025991976982587.f1 j ≠ x) m =
      m - ((m + 4) / 6 + m / 6) := by
    intro m
    induction m with
    | zero => rfl
    | succ m IH =>
      rw [Nat.count_succ, IH]
      by_cases hbad : m % 6 = 1 ∨ m % 6 = 5
      · have hpm : ¬ ∀ j, P3340025991976982587.f1 j ≠ m := by
          intro hp
          have hx := (hp_iff m).mp hp
          rcases hbad with h | h <;> omega
        rw [if_neg hpm]
        omega
      · have hpm : ∀ j, P3340025991976982587.f1 j ≠ m := (hp_iff m).mpr (by omega)
        rw [if_pos hpm]
        omega
  have hrec : ∀ n : ℕ, A047229.P14164567933214653390.a n =
      ((6 * (n / 4) + n % 4 + (n % 4 + 2) / 3 : ℕ) : ℤ) := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n IH
    by_cases hn : n < 5
    · have hlt : n < ([(0 : ℤ), 2, 3, 4, 6] : List ℤ).length := hn
      simp only [A047229.P14164567933214653390.a]
      rw [SequenceMachineLib.rec_of_lt _ _ hlt]
      interval_cases n <;> rfl
    · have hn5 : 5 ≤ n := by omega
      have hstep_eq : A047229.P14164567933214653390.a n =
          A047229.P14164567933214653390.a (n - 1) + A047229.P14164567933214653390.a (n - 4) -
          A047229.P14164567933214653390.a (n - 5) := by
        have hlen : ([(0 : ℤ), 2, 3, 4, 6] : List ℤ).length ≤ n := hn5
        have h1 : n - 1 < n := by omega
        have h4 : n - 4 < n := by omega
        have h5 : n - 5 < n := by omega
        simp only [A047229.P14164567933214653390.a]
        rw [SequenceMachineLib.rec_of_le _ _ hlen]
        dsimp only []
        rw [if_pos h1, if_pos h4, if_pos h5]
      obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ n = 4 * q + r :=
        ⟨n / 4, n % 4, by omega, by omega⟩
      rw [hstep_eq, IH (4 * q + r - 1) (by omega), IH (4 * q + r - 4) (by omega),
        IH (4 * q + r - 5) (by omega)]
      interval_cases r <;> omega
  have ha_eq : ∀ k : ℕ, P3340025991976982587.a k =
      Nat.nth (fun x => ∀ j, P3340025991976982587.f1 j ≠ x) k := by
    intro k
    simp only [P3340025991976982587.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
  intro n
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ n = 4 * q + r :=
    ⟨n / 4, n % 4, by omega, by omega⟩
  interval_cases r
  · have hpC : ∀ j, P3340025991976982587.f1 j ≠
        6 * ((4 * q + 0) / 4) + (4 * q + 0) % 4 + (((4 * q + 0) % 4 + 2) / 3) :=
      (hp_iff _).mpr (by omega)
    have hcountC : Nat.count (fun x => ∀ j, P3340025991976982587.f1 j ≠ x)
        (6 * ((4 * q + 0) / 4) + (4 * q + 0) % 4 + (((4 * q + 0) % 4 + 2) / 3)) = 4 * q + 0 := by
      rw [hcount]
      omega
    have hnth0 := Nat.nth_count (p := fun x => ∀ j, P3340025991976982587.f1 j ≠ x) hpC
    rw [hcountC] at hnth0
    rw [ha_eq, hnth0]
    show ((6 * ((4 * q + 0) / 4) + (4 * q + 0) % 4 + (((4 * q + 0) % 4 + 2) / 3) : ℕ) : ℤ) =
      A047229.P14164567933214653390.a (4 * q + 0)
    rw [hrec]
  · have hpC : ∀ j, P3340025991976982587.f1 j ≠
        6 * ((4 * q + 1) / 4) + (4 * q + 1) % 4 + (((4 * q + 1) % 4 + 2) / 3) :=
      (hp_iff _).mpr (by omega)
    have hcountC : Nat.count (fun x => ∀ j, P3340025991976982587.f1 j ≠ x)
        (6 * ((4 * q + 1) / 4) + (4 * q + 1) % 4 + (((4 * q + 1) % 4 + 2) / 3)) = 4 * q + 1 := by
      rw [hcount]
      omega
    have hnth0 := Nat.nth_count (p := fun x => ∀ j, P3340025991976982587.f1 j ≠ x) hpC
    rw [hcountC] at hnth0
    rw [ha_eq, hnth0]
    show ((6 * ((4 * q + 1) / 4) + (4 * q + 1) % 4 + (((4 * q + 1) % 4 + 2) / 3) : ℕ) : ℤ) =
      A047229.P14164567933214653390.a (4 * q + 1)
    rw [hrec]
  · have hpC : ∀ j, P3340025991976982587.f1 j ≠
        6 * ((4 * q + 2) / 4) + (4 * q + 2) % 4 + (((4 * q + 2) % 4 + 2) / 3) :=
      (hp_iff _).mpr (by omega)
    have hcountC : Nat.count (fun x => ∀ j, P3340025991976982587.f1 j ≠ x)
        (6 * ((4 * q + 2) / 4) + (4 * q + 2) % 4 + (((4 * q + 2) % 4 + 2) / 3)) = 4 * q + 2 := by
      rw [hcount]
      omega
    have hnth0 := Nat.nth_count (p := fun x => ∀ j, P3340025991976982587.f1 j ≠ x) hpC
    rw [hcountC] at hnth0
    rw [ha_eq, hnth0]
    show ((6 * ((4 * q + 2) / 4) + (4 * q + 2) % 4 + (((4 * q + 2) % 4 + 2) / 3) : ℕ) : ℤ) =
      A047229.P14164567933214653390.a (4 * q + 2)
    rw [hrec]
  · have hpC : ∀ j, P3340025991976982587.f1 j ≠
        6 * ((4 * q + 3) / 4) + (4 * q + 3) % 4 + (((4 * q + 3) % 4 + 2) / 3) :=
      (hp_iff _).mpr (by omega)
    have hcountC : Nat.count (fun x => ∀ j, P3340025991976982587.f1 j ≠ x)
        (6 * ((4 * q + 3) / 4) + (4 * q + 3) % 4 + (((4 * q + 3) % 4 + 2) / 3)) = 4 * q + 3 := by
      rw [hcount]
      omega
    have hnth0 := Nat.nth_count (p := fun x => ∀ j, P3340025991976982587.f1 j ≠ x) hpC
    rw [hcountC] at hnth0
    rw [ha_eq, hnth0]
    show ((6 * ((4 * q + 3) / 4) + (4 * q + 3) % 4 + (((4 * q + 3) % 4 + 2) / 3) : ℕ) : ℤ) =
      A047229.P14164567933214653390.a (4 * q + 3)
    rw [hrec]
