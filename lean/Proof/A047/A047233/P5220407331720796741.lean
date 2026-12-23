import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[or(2, n)-1]+n` -/
theorem A047233.P5220407331720796741.correct : A047233.P5220407331720796741.Spec := by
  intro n
  classical
  have htb : ∀ a b i : ℕ, (Nat.lor a b).testBit i =
      (a.testBit i || b.testBit i) := by
    intro a b i
    rw [show Nat.lor a b = a ||| b from rfl, Nat.testBit_lor]
  have hbit1_t : ∀ x : ℕ, x.testBit 1 = true → (x / 2) % 2 = 1 := by
    intro x hx
    have hx' : x.testBit (Nat.succ 0) = true := hx
    rw [Nat.testBit_succ, Nat.testBit_zero] at hx'
    simpa using hx'
  have hbit1_of : ∀ x : ℕ, (x / 2) % 2 = 1 → x.testBit 1 = true := by
    intro x hx
    show x.testBit (Nat.succ 0) = true
    rw [Nat.testBit_succ, Nat.testBit_zero, hx]
    simp
  have h2tb0 : (2 : ℕ).testBit 0 = false := by decide
  have h2tb1 : (2 : ℕ).testBit 1 = true := by decide
  have h2tb_ge : ∀ i : ℕ, (2 : ℕ).testBit (Nat.succ (Nat.succ i)) = false := by
    intro i
    rw [Nat.testBit_succ, Nat.testBit_succ]
    simp
  have hlor_self : ∀ m : ℕ, m % 4 = 2 ∨ m % 4 = 3 → Nat.lor 2 m = m := by
    intro m hm
    apply Nat.eq_of_testBit_eq
    intro i
    rw [htb]
    cases i with
    | zero => simp [h2tb0]
    | succ i =>
      cases i with
      | zero =>
        have hm1 : m.testBit 1 = true := hbit1_of m (by omega)
        simp [h2tb1, hm1]
      | succ i => simp [h2tb_ge i]
  have hlor_mod23 : ∀ j : ℕ, (Nat.lor 2 j) % 4 = 2 ∨ (Nat.lor 2 j) % 4 = 3 := by
    intro j
    have hb1 : (Nat.lor 2 j).testBit 1 = true := by
      rw [htb]
      simp [h2tb1]
    have h := hbit1_t _ hb1
    omega
  have hf1 : ∀ j : ℕ, P5220407331720796741.f1 j = (Nat.lor 2 j : ℤ) - 1 := by
    intro j
    simp only [P5220407331720796741.f1, SequenceMachineLib.memo_apply]
  have hp_iff : ∀ x : ℕ, (∀ j, P5220407331720796741.f1 j ≠ (x : ℤ)) ↔
      x % 4 = 0 ∨ x % 4 = 3 := by
    intro x
    constructor
    · intro h
      have hne1 : x % 4 ≠ 1 := by
        intro hx
        apply h (x + 1)
        rw [hf1, hlor_self _ (by omega)]
        push_cast
        omega
      have hne2 : x % 4 ≠ 2 := by
        intro hx
        apply h (x + 1)
        rw [hf1, hlor_self _ (by omega)]
        push_cast
        omega
      omega
    · intro hx j hj
      rw [hf1] at hj
      have hnat : Nat.lor 2 j = x + 1 := by omega
      have hmod := hlor_mod23 j
      rw [hnat] at hmod
      omega
  have hcount : ∀ m : ℕ,
      Nat.count (fun x => ∀ j, P5220407331720796741.f1 j ≠ (x : ℤ)) m =
        m / 4 + (m + 3) / 4 := by
    intro m
    induction m with
    | zero => rfl
    | succ m IH =>
      rw [Nat.count_succ, IH]
      by_cases hm : m % 4 = 0 ∨ m % 4 = 3
      · have hpm : ∀ j, P5220407331720796741.f1 j ≠ (m : ℤ) := (hp_iff m).mpr hm
        rw [if_pos hpm]
        omega
      · have hpm : ¬ ∀ j, P5220407331720796741.f1 j ≠ (m : ℤ) :=
          fun hp => hm ((hp_iff m).mp hp)
        rw [if_neg hpm]
        omega
  have hpC : ∀ j, P5220407331720796741.f1 j ≠ ((2 * n + n % 2 : ℕ) : ℤ) := by
    apply (hp_iff _).mpr
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [hk]
      have h2 : (k + k) % 2 = 0 := by omega
      rw [h2]
      left
      omega
    · rw [hk]
      have h2 : (2 * k + 1) % 2 = 1 := by omega
      rw [h2]
      right
      omega
  have hcountC : Nat.count (fun x => ∀ j, P5220407331720796741.f1 j ≠ (x : ℤ))
      (2 * n + n % 2) = n := by
    rw [hcount]
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [hk]
      have h2 : (k + k) % 2 = 0 := by omega
      rw [h2]
      have e1 : 2 * (k + k) + 0 = 4 * k := by ring
      rw [e1]
      have e2 : 4 * k + 3 = 4 * k + 3 := rfl
      omega
    · rw [hk]
      have h2 : (2 * k + 1) % 2 = 1 := by omega
      rw [h2]
      have e1 : 2 * (2 * k + 1) + 1 = 4 * k + 3 := by ring
      rw [e1]
      have e2 : 4 * k + 3 + 3 = 4 * k + 6 := by ring
      rw [e2]
      omega
  have hnth : Nat.nth (fun x => ∀ j, P5220407331720796741.f1 j ≠ (x : ℤ)) n =
      2 * n + n % 2 := by
    have h := Nat.nth_count
      (p := fun x => ∀ j, P5220407331720796741.f1 j ≠ (x : ℤ)) hpC
    rw [hcountC] at h
    exact h
  have hb0 : P16963656262737619274.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt [0]
      (fun n a => (6 * (n + 1) : ℤ) - a (n - 1) - 8)
      (show 0 < ([0] : List ℤ).length by decide)
    simpa [P16963656262737619274.a] using h
  have hb_step : ∀ n : ℕ, 1 ≤ n →
      P16963656262737619274.a n =
        (6 * (n + 1) : ℤ) - P16963656262737619274.a (n - 1) - 8 := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le [0]
      (fun n a => (6 * (n + 1) : ℤ) - a (n - 1) - 8)
      (show ([0] : List ℤ).length ≤ n by simpa using hn)
    have hlt : n - 1 < n := by omega
    simpa [P16963656262737619274.a, hlt] using h
  have hb : ∀ n : ℕ, P16963656262737619274.a n =
      3 * (n : ℤ) + (((n % 2) : ℕ) : ℤ) := by
    intro n
    induction n with
    | zero =>
      rw [hb0]
      simp
    | succ n IH =>
      rw [hb_step (n + 1) (by omega), show n + 1 - 1 = n by omega, IH]
      have hrel : (n + 1) % 2 + n % 2 = 1 := by omega
      omega
  have ha_eq : ∀ k : ℕ, P5220407331720796741.a k =
      Nat.nth (fun x => ∀ j, P5220407331720796741.f1 j ≠ (x : ℤ)) k + k := by
    intro k
    simp only [P5220407331720796741.a, SequenceMachineLib.memo_apply,
      SequenceMachineLib.nth_eq]
  rw [ha_eq n, hnth,
    show A047233 (n + 1) = P16963656262737619274.a n from rfl, hb n]
  push_cast
  omega
