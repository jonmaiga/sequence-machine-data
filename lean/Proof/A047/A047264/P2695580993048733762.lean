import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `2*fp[or(1, n)]+n` -/
theorem A047264.P2695580993048733762.correct : A047264.P2695580993048733762.Spec := by
  intro n
  have hlor : ∀ j : ℕ, Nat.lor 1 j = 2 * (j / 2) + 1 := by
    intro j
    apply Nat.eq_of_testBit_eq
    intro i
    change ((1 : ℕ) ||| j).testBit i = (2 * (j / 2) + 1).testBit i
    rw [Nat.testBit_lor]
    cases i with
    | zero =>
        have hmod : (2 * (j / 2) + 1) % 2 = 1 := by omega
        simp [Nat.testBit_zero, Nat.odd_iff, hmod]
    | succ i =>
        simp only [Nat.testBit_succ]
        have hdiv : (2 * (j / 2) + 1) / 2 = j / 2 := by omega
        rw [hdiv]
        simp
  have hnthNat : ∀ m : ℕ,
      Nat.nth (fun j => m < P2695580993048733762.f1 j) 0 = m + m % 2 := by
    intro m
    have hp : ∀ j : ℕ, (m < P2695580993048733762.f1 j) ↔
        m < 2 * (j / 2) + 1 := by
      intro j
      have hf : P2695580993048733762.f1 j = 2 * (j / 2) + 1 := by
        simp only [P2695580993048733762.f1, SequenceMachineLib.memo_apply]
        exact hlor j
      rw [hf]
    have hm_p : m < P2695580993048733762.f1 (m + m % 2) := by
      rw [hp (m + m % 2)]
      omega
    have hm_not : ∀ j : ℕ, j < m + m % 2 →
        ¬ (m < P2695580993048733762.f1 j) := by
      intro j hj hpj
      rw [hp j] at hpj
      omega
    have hcount_gen : ∀ k : ℕ, (∀ j : ℕ, j < k →
        ¬ (m < P2695580993048733762.f1 j)) →
        Nat.count (fun j => m < P2695580993048733762.f1 j) k = 0 := by
      intro k
      induction k with
      | zero =>
          intro _
          rfl
      | succ k ih =>
          intro hk
          have hk0 : ∀ j : ℕ, j < k →
              ¬ (m < P2695580993048733762.f1 j) :=
            fun j hj => hk j (by omega)
          have hkk : ¬ (m < P2695580993048733762.f1 k) := hk k (by omega)
          rw [Nat.count_succ, ih hk0]
          simp [hkk]
    have hcount : Nat.count (fun j => m < P2695580993048733762.f1 j)
        (m + m % 2) = 0 := hcount_gen _ hm_not
    have h := Nat.nth_count (p := fun j => m < P2695580993048733762.f1 j) hm_p
    rw [hcount] at h
    exact h
  have ha : ∀ m : ℕ, P2695580993048733762.a m = 2 * (m + m % 2) + m := by
    intro m
    simp only [P2695580993048733762.a, SequenceMachineLib.memo_apply]
    rw [SequenceMachineLib.nth_eq, hnthNat m]
  have h0 : P12676331808566527065.a 0 = 0 := by
    have hlen : ([0] : List ℤ).length = 1 := rfl
    have h := SequenceMachineLib.rec_of_lt ([0] : List ℤ)
      (fun n a => (6 * (n + 1) : ℤ) - a (n - 1) - 7) (n := 0) (by omega)
    simpa [P12676331808566527065.a] using h
  have hrec : ∀ k : ℕ, 1 ≤ k →
      P12676331808566527065.a k =
        (6 * ((k : ℤ) + 1)) - P12676331808566527065.a (k - 1) - 7 := by
    intro k hk
    have hlen : ([0] : List ℤ).length = 1 := rfl
    have h := SequenceMachineLib.rec_of_le ([0] : List ℤ)
      (fun n a => (6 * (n + 1) : ℤ) - a (n - 1) - 7) (n := k) (by omega)
    have hk1 : k - 1 < k := by omega
    simpa [P12676331808566527065.a, hk1] using h
  have hb : ∀ m : ℕ, P12676331808566527065.a m =
      (↑(2 * (m + m % 2) + m) : ℤ) := by
    intro m
    induction m with
    | zero =>
        rw [h0]
        simp
    | succ m ih =>
        rw [hrec (m + 1) (by omega), Nat.add_sub_cancel, ih]
        push_cast
        omega
  have hA : A047264 (n + 1) = P12676331808566527065.a n := by
    simp [A047264]
  rw [hA, ha n, hb n]
