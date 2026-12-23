import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `comp[abs(xor(3*n, -2))]` -/
theorem A047260.P3321961007680804267.correct : A047260.P3321961007680804267.Spec := by
  classical
  intro n
  have hf_nat : ∀ j, A047260.P3321961007680804267.f1 j = ((Nat.xor (3 * j) 1 + 1 : ℕ) : ℤ) := by
    intro j
    simp only [A047260.P3321961007680804267.f1, SequenceMachineLib.memo_apply]
    have h3 : (3 * (j : ℤ)) = (((3 * j : ℕ)) : ℤ) := by
      push_cast
      ring
    rw [h3]
    have hneg : (-2 : ℤ) = Int.negSucc 1 := by decide
    rw [hneg]
    have hx : Int.xor (((3 * j : ℕ)) : ℤ) (Int.negSucc 1) = Int.negSucc (Nat.xor (3 * j) 1) := rfl
    rw [hx, Int.negSucc_eq, abs_neg]
    push_cast
    exact abs_of_nonneg (by positivity)
  have hx1 : ∀ t : ℕ, Nat.xor t 1 = 2 * (t / 2) + ((t % 2) ^^^ 1) := by
    intro t
    have hd : (Nat.xor t 1) / 2 = t / 2 := by
      have h : (Nat.xor t 1) / (2 ^ 1) = (t / (2 ^ 1)) ^^^ (1 / (2 ^ 1)) := Nat.xor_div_two_pow
      simpa using h
    have hm : (Nat.xor t 1) % 2 = (t % 2) ^^^ 1 := by
      have h : (Nat.xor t 1) % (2 ^ 1) = (t % (2 ^ 1)) ^^^ (1 % (2 ^ 1)) := Nat.xor_mod_two_pow
      simpa using h
    omega
  have hf_even : ∀ k, A047260.P3321961007680804267.f1 (2 * k) = (((6 * k + 2 : ℕ)) : ℤ) := by
    intro k
    rw [hf_nat]
    have h := hx1 (3 * (2 * k))
    have hv : ((0 : ℕ) ^^^ 1) = 1 := by decide
    rw [show (3 * (2 * k)) / 2 = 3 * k by omega, show (3 * (2 * k)) % 2 = 0 by omega, hv] at h
    rw [h]
    push_cast
    ring
  have hf_odd : ∀ k, A047260.P3321961007680804267.f1 (2 * k + 1) = (((6 * k + 3 : ℕ)) : ℤ) := by
    intro k
    rw [hf_nat]
    have h := hx1 (3 * (2 * k + 1))
    have hv : ((1 : ℕ) ^^^ 1) = 0 := by decide
    rw [show (3 * (2 * k + 1)) / 2 = 3 * k + 1 by omega, show (3 * (2 * k + 1)) % 2 = 1 by omega, hv] at h
    rw [h]
    push_cast
    ring
  have hpred : ∀ x : ℕ, (∀ j, A047260.P3321961007680804267.f1 j ≠ (x : ℤ)) ↔
      (x % 6 = 0 ∨ x % 6 = 1 ∨ x % 6 = 4 ∨ x % 6 = 5) := by
    intro x
    constructor
    · intro h
      have hx6 : x % 6 = 0 ∨ x % 6 = 1 ∨ x % 6 = 2 ∨ x % 6 = 3 ∨ x % 6 = 4 ∨ x % 6 = 5 := by omega
      rcases hx6 with h6 | h6 | h6 | h6 | h6 | h6
      · exact Or.inl h6
      · exact Or.inr (Or.inl h6)
      · exfalso
        apply h (2 * (x / 6))
        rw [hf_even]
        exact_mod_cast (show 6 * (x / 6) + 2 = x by omega)
      · exfalso
        apply h (2 * (x / 6) + 1)
        rw [hf_odd]
        exact_mod_cast (show 6 * (x / 6) + 3 = x by omega)
      · exact Or.inr (Or.inr (Or.inl h6))
      · exact Or.inr (Or.inr (Or.inr h6))
    · intro hcon j hj
      have hj2 : j % 2 = 0 ∨ j % 2 = 1 := by omega
      rcases hj2 with hj2 | hj2
      · have hj_eq : j = 2 * (j / 2) := by omega
        rw [hj_eq, hf_even] at hj
        have hnat : 6 * (j / 2) + 2 = x := by exact_mod_cast hj
        omega
      · have hj_eq : j = 2 * (j / 2) + 1 := by omega
        rw [hj_eq, hf_odd] at hj
        have hnat : 6 * (j / 2) + 3 = x := by exact_mod_cast hj
        omega
  have hfun : (fun x : ℕ => ∀ j, A047260.P3321961007680804267.f1 j ≠ (x : ℤ)) =
      (fun x : ℕ => x % 6 = 0 ∨ x % 6 = 1 ∨ x % 6 = 4 ∨ x % 6 = 5) :=
    funext fun x => propext (hpred x)
  have hb0 : A047260.P13222535487743843889.a 0 = 0 := by
    simpa [A047260.P13222535487743843889.a] using
      SequenceMachineLib.rec_of_lt [0, 1, 4, 5] (fun n a => a (n - 4) + 6) (n := 0) (by decide)
  have hb1 : A047260.P13222535487743843889.a 1 = 1 := by
    simpa [A047260.P13222535487743843889.a] using
      SequenceMachineLib.rec_of_lt [0, 1, 4, 5] (fun n a => a (n - 4) + 6) (n := 1) (by decide)
  have hb2 : A047260.P13222535487743843889.a 2 = 4 := by
    simpa [A047260.P13222535487743843889.a] using
      SequenceMachineLib.rec_of_lt [0, 1, 4, 5] (fun n a => a (n - 4) + 6) (n := 2) (by decide)
  have hb3 : A047260.P13222535487743843889.a 3 = 5 := by
    simpa [A047260.P13222535487743843889.a] using
      SequenceMachineLib.rec_of_lt [0, 1, 4, 5] (fun n a => a (n - 4) + 6) (n := 3) (by decide)
  have hb4 : ∀ n, A047260.P13222535487743843889.a (n + 4) = A047260.P13222535487743843889.a n + 6 := by
    intro n
    have h := SequenceMachineLib.rec_of_le [0, 1, 4, 5] (fun m a => a (m - 4) + 6) (n := n + 4)
      (by show 4 ≤ n + 4; omega)
    have hlt : n < n + 4 := by omega
    have hsub : n + 4 - 4 = n := by omega
    simpa [A047260.P13222535487743843889.a, hsub, hlt] using h
  have hcount6 : ∀ m, Nat.count (fun x : ℕ => x % 6 = 0 ∨ x % 6 = 1 ∨ x % 6 = 4 ∨ x % 6 = 5) (m + 6) =
      Nat.count (fun x : ℕ => x % 6 = 0 ∨ x % 6 = 1 ∨ x % 6 = 4 ∨ x % 6 = 5) m + 4 := by
    intro m
    have step : ∀ t : ℕ, Nat.count (fun x : ℕ => x % 6 = 0 ∨ x % 6 = 1 ∨ x % 6 = 4 ∨ x % 6 = 5) (t + 1) =
        Nat.count (fun x : ℕ => x % 6 = 0 ∨ x % 6 = 1 ∨ x % 6 = 4 ∨ x % 6 = 5) t +
        (if (fun x : ℕ => x % 6 = 0 ∨ x % 6 = 1 ∨ x % 6 = 4 ∨ x % 6 = 5) t then 1 else 0) := by
      intro t
      rw [Nat.count_succ]
    rw [show m + 6 = (m + 5) + 1 by omega, step, show m + 5 = (m + 4) + 1 by omega, step,
      show m + 4 = (m + 3) + 1 by omega, step, show m + 3 = (m + 2) + 1 by omega, step,
      show m + 2 = (m + 1) + 1 by omega, step, step]
    have hm : m % 6 = 0 ∨ m % 6 = 1 ∨ m % 6 = 2 ∨ m % 6 = 3 ∨ m % 6 = 4 ∨ m % 6 = 5 := by omega
    rcases hm with hm | hm | hm | hm | hm | hm <;> simp [Nat.add_mod, hm] <;> omega
  have hconj : ∀ n, Nat.count (fun x : ℕ => x % 6 = 0 ∨ x % 6 = 1 ∨ x % 6 = 4 ∨ x % 6 = 5)
        (A047260.P13222535487743843889.a n) = n ∧
      ((A047260.P13222535487743843889.a n) % 6 = 0 ∨ (A047260.P13222535487743843889.a n) % 6 = 1 ∨
        (A047260.P13222535487743843889.a n) % 6 = 4 ∨ (A047260.P13222535487743843889.a n) % 6 = 5) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n < 4
      · interval_cases n <;> simp only [hb0, hb1, hb2, hb3] <;> exact ⟨by decide, by decide⟩
      · have hBn : A047260.P13222535487743843889.a n = A047260.P13222535487743843889.a (n - 4) + 6 := by
          have h := hb4 (n - 4)
          rwa [show n - 4 + 4 = n by omega] at h
        rw [hBn, hcount6]
        have ih' := ih (n - 4) (by omega)
        constructor
        · have h1 := ih'.1
          omega
        · have h2 := ih'.2
          omega
  have hcountB : ∀ n, Nat.count (fun x : ℕ => x % 6 = 0 ∨ x % 6 = 1 ∨ x % 6 = 4 ∨ x % 6 = 5)
      (A047260.P13222535487743843889.a n) = n := fun n => (hconj n).1
  have hnth : Nat.nth (fun x : ℕ => x % 6 = 0 ∨ x % 6 = 1 ∨ x % 6 = 4 ∨ x % 6 = 5) n =
      A047260.P13222535487743843889.a n := by
    have h : Nat.nth (fun x : ℕ => x % 6 = 0 ∨ x % 6 = 1 ∨ x % 6 = 4 ∨ x % 6 = 5)
        (Nat.count (fun x : ℕ => x % 6 = 0 ∨ x % 6 = 1 ∨ x % 6 = 4 ∨ x % 6 = 5)
          (A047260.P13222535487743843889.a n)) = A047260.P13222535487743843889.a n :=
      Nat.nth_count (p := (fun x : ℕ => x % 6 = 0 ∨ x % 6 = 1 ∨ x % 6 = 4 ∨ x % 6 = 5)) (hconj n).2
    rwa [hcountB n] at h
  have nth_congr : ∀ {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q],
      p = q → ∀ k : ℕ, Nat.nth p k = Nat.nth q k := by
    intro p q ip iq hpq k
    subst hpq
    have hi : ip = iq := Subsingleton.elim ip iq
    subst hi
    rfl
  have ha : A047260.P3321961007680804267.a n = A047260.P13222535487743843889.a n := by
    simp only [A047260.P3321961007680804267.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    rw [nth_congr hfun n]
    exact hnth
  rw [ha]
  simp only [A047260, Nat.add_sub_cancel]
