import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[A047274(n+1)+1]` -/
theorem A047308.P9314270043036120721.correct : A047308.P9314270043036120721.Spec := by
  intro n
  classical
  have hB0 : A047274.P7752692210425031981.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt [(0 : ℤ)]
      (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 13) (n := 0) (by simp)
    simpa [A047274.P7752692210425031981.a] using h
  have hstep : ∀ n : ℕ, 1 ≤ n →
      A047274.P7752692210425031981.a n =
        7 * ((n : ℤ) + 1) - A047274.P7752692210425031981.a (n - 1) - 13 := by
    intro n hn
    have hlt : n - 1 < n := by omega
    have h := SequenceMachineLib.rec_of_le [(0 : ℤ)]
      (fun n a => (7 * (n + 1) : ℤ) - a (n - 1) - 13) (n := n) (by simpa using hn)
    simpa [A047274.P7752692210425031981.a, hlt] using h
  have hpair : ∀ k : ℕ,
      A047274.P7752692210425031981.a (2 * k) = 7 * (k : ℤ) ∧
        A047274.P7752692210425031981.a (2 * k + 1) = 7 * (k : ℤ) + 1 := by
    intro k
    induction k with
    | zero =>
      constructor
      · simpa using hB0
      · have h := hstep 1 (by norm_num)
        simpa [hB0] using h
    | succ k ih =>
      obtain ⟨ih1, ih2⟩ := ih
      have hEven : A047274.P7752692210425031981.a (2 * (k + 1)) =
          7 * ((k + 1 : ℕ) : ℤ) := by
        have h := hstep (2 * k + 2) (by omega)
        rw [show 2 * k + 2 - 1 = 2 * k + 1 by omega, ih2] at h
        have e : 2 * (k + 1) = 2 * k + 2 := by ring
        rw [e, h]
        push_cast
        ring
      have hOdd : A047274.P7752692210425031981.a (2 * (k + 1) + 1) =
          7 * ((k + 1 : ℕ) : ℤ) + 1 := by
        have h := hstep (2 * k + 3) (by omega)
        rw [show 2 * k + 3 - 1 = 2 * k + 2 by omega] at h
        have hEven' : A047274.P7752692210425031981.a (2 * k + 2) =
            7 * ((k + 1 : ℕ) : ℤ) := by
          have e : 2 * (k + 1) = 2 * k + 2 := by ring
          rw [← e]
          exact hEven
        rw [hEven'] at h
        have e2 : 2 * (k + 1) + 1 = 2 * k + 3 := by ring
        rw [e2, h]
        push_cast
        ring
      exact ⟨hEven, hOdd⟩
  have hf1B : ∀ j : ℕ, A047308.P9314270043036120721.f1 j =
      A047274.P7752692210425031981.a j + 1 := by
    intro j
    simp [A047308.P9314270043036120721.f1, A047274,
      SequenceMachineLib.memo_apply]
  have hp_iff : ∀ x : ℕ,
      (∀ j, A047308.P9314270043036120721.f1 j ≠ (x : ℤ)) ↔
        x % 7 ≠ 1 ∧ x % 7 ≠ 2 := by
    intro x
    constructor
    · intro h
      constructor
      · intro hx
        apply h (2 * (x / 7))
        rw [hf1B, (hpair (x / 7)).1]
        have hxZ : (x : ℤ) = 7 * ((x / 7 : ℕ) : ℤ) + 1 := by
          have hxn : x = 7 * (x / 7) + 1 := by omega
          exact_mod_cast hxn
        omega
      · intro hx
        apply h (2 * (x / 7) + 1)
        rw [hf1B, (hpair (x / 7)).2]
        have hxZ : (x : ℤ) = 7 * ((x / 7 : ℕ) : ℤ) + 2 := by
          have hxn : x = 7 * (x / 7) + 2 := by omega
          exact_mod_cast hxn
        omega
    · intro hx j hj
      rw [hf1B] at hj
      have hc : j = 2 * (j / 2) ∨ j = 2 * (j / 2) + 1 := by omega
      rcases hc with hc | hc
      · rw [hc, (hpair (j / 2)).1] at hj
        apply hx.1
        omega
      · rw [hc, (hpair (j / 2)).2] at hj
        apply hx.2
        omega
  have hcount : ∀ m : ℕ,
      Nat.count (fun x => ∀ j, A047308.P9314270043036120721.f1 j ≠ (x : ℤ)) m =
        m - ((m + 5) / 7 + (m + 4) / 7) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      by_cases h1 : m % 7 = 1
      · have hpm : ¬ ∀ j, A047308.P9314270043036120721.f1 j ≠ (m : ℤ) :=
          fun hp => ((hp_iff m).mp hp).1 h1
        rw [if_neg hpm]
        omega
      · by_cases h2 : m % 7 = 2
        · have hpm : ¬ ∀ j, A047308.P9314270043036120721.f1 j ≠ (m : ℤ) :=
            fun hp => ((hp_iff m).mp hp).2 h2
          rw [if_neg hpm]
          omega
        · have hpm : ∀ j, A047308.P9314270043036120721.f1 j ≠ (m : ℤ) :=
            (hp_iff m).mpr ⟨h1, h2⟩
          rw [if_pos hpm]
          omega
  set q := (n + 4) / 5 with hq
  have hqlo : (n : ℚ) ≤ 5 * (q : ℚ) := by
    have h : n ≤ 5 * q := by omega
    exact_mod_cast h
  have hqhi : (5 : ℚ) * (q : ℚ) ≤ (n : ℚ) + 4 := by
    have h : 5 * q ≤ n + 4 := by omega
    exact_mod_cast h
  have hceil : ⌈(n : ℚ) / 5⌉ = (q : ℤ) := by
    rw [Int.ceil_eq_iff]
    simp only [Int.cast_natCast]
    constructor <;> linarith
  have hpT : ∀ j, A047308.P9314270043036120721.f1 j ≠ ((n + 2 * q : ℕ) : ℤ) :=
    (hp_iff (n + 2 * q)).mpr ⟨by omega, by omega⟩
  have hcountT : Nat.count
      (fun x => ∀ j, A047308.P9314270043036120721.f1 j ≠ (x : ℤ)) (n + 2 * q) = n := by
    rw [hcount]
    omega
  have hnth : Nat.nth
      (fun x => ∀ j, A047308.P9314270043036120721.f1 j ≠ (x : ℤ)) n = n + 2 * q := by
    have h := Nat.nth_count
      (p := fun x => ∀ j, A047308.P9314270043036120721.f1 j ≠ (x : ℤ)) hpT
    rw [hcountT] at h
    exact h
  have ha : A047308.P9314270043036120721.a n = n + 2 * q := by
    simp only [A047308.P9314270043036120721.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
    exact hnth
  rw [ha]
  simp only [A047308, A047308.P17500574212671478449.a,
    SequenceMachineLib.memo_apply, Nat.add_sub_cancel]
  rw [hceil]
  push_cast
  ring
