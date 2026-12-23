import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `record[or(5, n)]-(n+2)` -/
theorem A047230.P2925613817990034658.correct : A047230.P2925613817990034658.Spec := by
  have htest0 : ∀ n : ℕ, n.testBit 0 = (n % 2).testBit 0 := by
    intro n
    have h := Nat.testBit_mod_two_pow n 1 0
    simpa using h.symm
  have hformula : ∀ q r : ℕ, r < 8 → ((8 * q + r) ||| 5) = 8 * q + (r ||| 5) := by
    intro q r hr
    have hs : r ||| 5 < 8 := by
      interval_cases r <;> decide
    have hlow : ∀ x : ℕ, x < 8 → ∀ i : ℕ, i < 3 → (8 * q + x).testBit i = x.testBit i := by
      intro x hx i hi
      interval_cases i
      · rw [htest0 (8 * q + x), htest0 x]
        have e : (8 * q + x) % 2 = x % 2 := by omega
        rw [e]
      · have e1 : (8 * q + x).testBit 1 = ((8 * q + x) / 2).testBit 0 := by
          show (8 * q + x).testBit (0 + 1) = ((8 * q + x) / 2).testBit 0
          rw [Nat.testBit_succ]
        have e2 : x.testBit 1 = (x / 2).testBit 0 := by
          show x.testBit (0 + 1) = (x / 2).testBit 0
          rw [Nat.testBit_succ]
        rw [e1, e2, htest0 ((8 * q + x) / 2), htest0 (x / 2)]
        have e : ((8 * q + x) / 2) % 2 = (x / 2) % 2 := by omega
        rw [e]
      · have e1 : (8 * q + x).testBit 2 = (((8 * q + x) / 2) / 2).testBit 0 := by
          show (8 * q + x).testBit (0 + 1 + 1) = (((8 * q + x) / 2) / 2).testBit 0
          rw [Nat.testBit_succ, Nat.testBit_succ]
        have e2 : x.testBit 2 = ((x / 2) / 2).testBit 0 := by
          show x.testBit (0 + 1 + 1) = ((x / 2) / 2).testBit 0
          rw [Nat.testBit_succ, Nat.testBit_succ]
        rw [e1, e2, htest0 (((8 * q + x) / 2) / 2), htest0 ((x / 2) / 2)]
        have e : (((8 * q + x) / 2) / 2) % 2 = ((x / 2) / 2) % 2 := by omega
        rw [e]
    have hhigh : ∀ x : ℕ, x < 8 → ∀ i : ℕ, (8 * q + x).testBit (i + 1 + 1 + 1) = q.testBit i := by
      intro x hx i
      rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
      have e : (8 * q + x) / 2 / 2 / 2 = q := by omega
      rw [e]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_lor]
    by_cases hi : i < 3
    · rw [hlow r hr i hi, hlow (r ||| 5) hs i hi, Nat.testBit_lor]
    · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 + 1 + 1 := ⟨i - 3, by omega⟩
      rw [hhigh r hr i', hhigh (r ||| 5) hs i']
      have h5 : Nat.testBit 5 (i' + 1 + 1 + 1) = false := by
        simp [Nat.testBit_succ]
      rw [h5]
      simp
  have hf_block : ∀ q r : ℕ, r < 8 → P2925613817990034658.f1 (8 * q + r) = 8 * q + (r ||| 5) := by
    intro q r hr
    simp only [P2925613817990034658.f1, SequenceMachineLib.memo_apply]
    have hc : Nat.lor 5 (8 * q + r) = (8 * q + r) ||| 5 := Nat.lor_comm 5 (8 * q + r)
    rw [hc]
    exact hformula q r hr
  have hf0 : ∀ q : ℕ, P2925613817990034658.f1 (8 * q + 0) = 8 * q + 5 := by
    intro q
    rw [hf_block q 0 (by norm_num)]
    have e : (0 ||| 5) = 5 := by decide
    rw [e]
  have hf1 : ∀ q : ℕ, P2925613817990034658.f1 (8 * q + 1) = 8 * q + 5 := by
    intro q
    rw [hf_block q 1 (by norm_num)]
    have e : (1 ||| 5) = 5 := by decide
    rw [e]
  have hf2 : ∀ q : ℕ, P2925613817990034658.f1 (8 * q + 2) = 8 * q + 7 := by
    intro q
    rw [hf_block q 2 (by norm_num)]
    have e : (2 ||| 5) = 7 := by decide
    rw [e]
  have hf3 : ∀ q : ℕ, P2925613817990034658.f1 (8 * q + 3) = 8 * q + 7 := by
    intro q
    rw [hf_block q 3 (by norm_num)]
    have e : (3 ||| 5) = 7 := by decide
    rw [e]
  have hf4 : ∀ q : ℕ, P2925613817990034658.f1 (8 * q + 4) = 8 * q + 5 := by
    intro q
    rw [hf_block q 4 (by norm_num)]
    have e : (4 ||| 5) = 5 := by decide
    rw [e]
  have hf5 : ∀ q : ℕ, P2925613817990034658.f1 (8 * q + 5) = 8 * q + 5 := by
    intro q
    rw [hf_block q 5 (by norm_num)]
    have e : (5 ||| 5) = 5 := by decide
    rw [e]
  have hf6 : ∀ q : ℕ, P2925613817990034658.f1 (8 * q + 6) = 8 * q + 7 := by
    intro q
    rw [hf_block q 6 (by norm_num)]
    have e : (6 ||| 5) = 7 := by decide
    rw [e]
  have hf7 : ∀ q : ℕ, P2925613817990034658.f1 (8 * q + 7) = 8 * q + 7 := by
    intro q
    rw [hf_block q 7 (by norm_num)]
    have e : (7 ||| 5) = 7 := by decide
    rw [e]
  have hf_le : ∀ n : ℕ, P2925613817990034658.f1 n ≤ n + 5 := by
    intro n
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r : ℕ, r < 8 ∧ n = 8 * q + r := ⟨n / 8, n % 8, Nat.mod_lt _ (by norm_num), by omega⟩
    rw [hf_block q r hr]
    interval_cases r <;> norm_num <;> omega
  have hP : ∀ j : ℕ, (∀ l < j, P2925613817990034658.f1 l < P2925613817990034658.f1 j) ↔ (j % 8 = 0 ∨ j % 8 = 2) := by
    intro j
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r : ℕ, r < 8 ∧ j = 8 * q + r := ⟨j / 8, j % 8, Nat.mod_lt _ (by norm_num), by omega⟩
    interval_cases r
    · constructor
      · intro _
        left
        omega
      · intro _ l hl
        rw [hf0 q]
        have hle := hf_le l
        omega
    · constructor
      · intro hlt
        exfalso
        have h := hlt (8 * q + 0) (by omega)
        rw [hf1 q, hf0 q] at h
        omega
      · intro hmod
        exfalso
        have e : (8 * q + 1) % 8 = 1 := by omega
        rcases hmod with hm | hm <;> omega
    · constructor
      · intro _
        right
        omega
      · intro _ l hl
        rw [hf2 q]
        have hle := hf_le l
        omega
    · constructor
      · intro hlt
        exfalso
        have h := hlt (8 * q + 2) (by omega)
        rw [hf3 q, hf2 q] at h
        omega
      · intro hmod
        exfalso
        have e : (8 * q + 3) % 8 = 3 := by omega
        rcases hmod with hm | hm <;> omega
    · constructor
      · intro hlt
        exfalso
        have h := hlt (8 * q + 0) (by omega)
        rw [hf4 q, hf0 q] at h
        omega
      · intro hmod
        exfalso
        have e : (8 * q + 4) % 8 = 4 := by omega
        rcases hmod with hm | hm <;> omega
    · constructor
      · intro hlt
        exfalso
        have h := hlt (8 * q + 0) (by omega)
        rw [hf5 q, hf0 q] at h
        omega
      · intro hmod
        exfalso
        have e : (8 * q + 5) % 8 = 5 := by omega
        rcases hmod with hm | hm <;> omega
    · constructor
      · intro hlt
        exfalso
        have h := hlt (8 * q + 2) (by omega)
        rw [hf6 q, hf2 q] at h
        omega
      · intro hmod
        exfalso
        have e : (8 * q + 6) % 8 = 6 := by omega
        rcases hmod with hm | hm <;> omega
    · constructor
      · intro hlt
        exfalso
        have h := hlt (8 * q + 2) (by omega)
        rw [hf7 q, hf2 q] at h
        omega
      · intro hmod
        exfalso
        have e : (8 * q + 7) % 8 = 7 := by omega
        rcases hmod with hm | hm <;> omega
  have hfun : (fun j : ℕ => ∀ l < j, P2925613817990034658.f1 l < P2925613817990034658.f1 j) = (fun j : ℕ => j % 8 = 0 ∨ j % 8 = 2) := by
    funext j
    exact propext (hP j)
  have hinf : {x : ℕ | x % 8 = 0 ∨ x % 8 = 2}.Infinite := by
    refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => 8 * n) ?_ ?_
    · intro a b hab
      have hab' : 8 * a = 8 * b := hab
      omega
    · intro k
      show (8 * k) % 8 = 0 ∨ (8 * k) % 8 = 2
      left
      omega
  have hcount : ∀ n : ℕ, Nat.count (fun j : ℕ => j % 8 = 0 ∨ j % 8 = 2) (8 * n) = 2 * n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        have m0 : (8 * n) % 8 = 0 := by omega
        have m1 : (8 * n + 1) % 8 = 1 := by omega
        have m2 : (8 * n + 2) % 8 = 2 := by omega
        have m3 : (8 * n + 3) % 8 = 3 := by omega
        have m4 : (8 * n + 4) % 8 = 4 := by omega
        have m5 : (8 * n + 5) % 8 = 5 := by omega
        have m6 : (8 * n + 6) % 8 = 6 := by omega
        have m7 : (8 * n + 7) % 8 = 7 := by omega
        have p0 : (8 * n) % 8 = 0 ∨ (8 * n) % 8 = 2 := Or.inl m0
        have p1 : ¬ ((8 * n + 1) % 8 = 0 ∨ (8 * n + 1) % 8 = 2) := by omega
        have p2 : (8 * n + 2) % 8 = 0 ∨ (8 * n + 2) % 8 = 2 := Or.inr m2
        have p3 : ¬ ((8 * n + 3) % 8 = 0 ∨ (8 * n + 3) % 8 = 2) := by omega
        have p4 : ¬ ((8 * n + 4) % 8 = 0 ∨ (8 * n + 4) % 8 = 2) := by omega
        have p5 : ¬ ((8 * n + 5) % 8 = 0 ∨ (8 * n + 5) % 8 = 2) := by omega
        have p6 : ¬ ((8 * n + 6) % 8 = 0 ∨ (8 * n + 6) % 8 = 2) := by omega
        have p7 : ¬ ((8 * n + 7) % 8 = 0 ∨ (8 * n + 7) % 8 = 2) := by omega
        have c8 : Nat.count (fun j : ℕ => j % 8 = 0 ∨ j % 8 = 2) (8 * (n + 1)) = Nat.count (fun j : ℕ => j % 8 = 0 ∨ j % 8 = 2) (8 * n + 7) + (if (fun j : ℕ => j % 8 = 0 ∨ j % 8 = 2) (8 * n + 7) then 1 else 0) := by
          conv_lhs => rw [show 8 * (n + 1) = (8 * n + 7) + 1 by ring]
          rw [Nat.count_succ]
        have c7 : Nat.count (fun j : ℕ => j % 8 = 0 ∨ j % 8 = 2) (8 * n + 7) = Nat.count (fun j : ℕ => j % 8 = 0 ∨ j % 8 = 2) (8 * n + 6) + (if (fun j : ℕ => j % 8 = 0 ∨ j % 8 = 2) (8 * n + 6) then 1 else 0) := by
          conv_lhs => rw [show 8 * n + 7 = (8 * n + 6) + 1 by ring]
          rw [Nat.count_succ]
        have c6 : Nat.count (fun j : ℕ => j % 8 = 0 ∨ j % 8 = 2) (8 * n + 6) = Nat.count (fun j : ℕ => j % 8 = 0 ∨ j % 8 = 2) (8 * n + 5) + (if (fun j : ℕ => j % 8 = 0 ∨ j % 8 = 2) (8 * n + 5) then 1 else 0) := by
          conv_lhs => rw [show 8 * n + 6 = (8 * n + 5) + 1 by ring]
          rw [Nat.count_succ]
        have c5 : Nat.count (fun j : ℕ => j % 8 = 0 ∨ j % 8 = 2) (8 * n + 5) = Nat.count (fun j : ℕ => j % 8 = 0 ∨ j % 8 = 2) (8 * n + 4) + (if (fun j : ℕ => j % 8 = 0 ∨ j % 8 = 2) (8 * n + 4) then 1 else 0) := by
          conv_lhs => rw [show 8 * n + 5 = (8 * n + 4) + 1 by ring]
          rw [Nat.count_succ]
        have c4 : Nat.count (fun j : ℕ => j % 8 = 0 ∨ j % 8 = 2) (8 * n + 4) = Nat.count (fun j : ℕ => j % 8 = 0 ∨ j % 8 = 2) (8 * n + 3) + (if (fun j : ℕ => j % 8 = 0 ∨ j % 8 = 2) (8 * n + 3) then 1 else 0) := by
          conv_lhs => rw [show 8 * n + 4 = (8 * n + 3) + 1 by ring]
          rw [Nat.count_succ]
        have c3 : Nat.count (fun j : ℕ => j % 8 = 0 ∨ j % 8 = 2) (8 * n + 3) = Nat.count (fun j : ℕ => j % 8 = 0 ∨ j % 8 = 2) (8 * n + 2) + (if (fun j : ℕ => j % 8 = 0 ∨ j % 8 = 2) (8 * n + 2) then 1 else 0) := by
          conv_lhs => rw [show 8 * n + 3 = (8 * n + 2) + 1 by ring]
          rw [Nat.count_succ]
        have c2 : Nat.count (fun j : ℕ => j % 8 = 0 ∨ j % 8 = 2) (8 * n + 2) = Nat.count (fun j : ℕ => j % 8 = 0 ∨ j % 8 = 2) (8 * n + 1) + (if (fun j : ℕ => j % 8 = 0 ∨ j % 8 = 2) (8 * n + 1) then 1 else 0) := by
          conv_lhs => rw [show 8 * n + 2 = (8 * n + 1) + 1 by ring]
          rw [Nat.count_succ]
        have c1 : Nat.count (fun j : ℕ => j % 8 = 0 ∨ j % 8 = 2) (8 * n + 1) = Nat.count (fun j : ℕ => j % 8 = 0 ∨ j % 8 = 2) (8 * n) + (if (fun j : ℕ => j % 8 = 0 ∨ j % 8 = 2) (8 * n) then 1 else 0) := by
          conv_lhs => rw [show 8 * n + 1 = (8 * n) + 1 by ring]
          rw [Nat.count_succ]
        rw [c8, c7, c6, c5, c4, c3, c2, c1, ih]
        simp [p0, p1, p2, p3, p4, p5, p6, p7] <;> omega
  have hcount2 : ∀ k : ℕ, Nat.count (fun j : ℕ => j % 8 = 0 ∨ j % 8 = 2) (8 * k + 2) = 2 * k + 1 := by
    intro k
    have m0 : (8 * k) % 8 = 0 := by omega
    have m1 : (8 * k + 1) % 8 = 1 := by omega
    have p0 : (8 * k) % 8 = 0 ∨ (8 * k) % 8 = 2 := Or.inl m0
    have p1 : ¬ ((8 * k + 1) % 8 = 0 ∨ (8 * k + 1) % 8 = 2) := by omega
    have d2 : Nat.count (fun j : ℕ => j % 8 = 0 ∨ j % 8 = 2) (8 * k + 2) = Nat.count (fun j : ℕ => j % 8 = 0 ∨ j % 8 = 2) (8 * k + 1) + (if (fun j : ℕ => j % 8 = 0 ∨ j % 8 = 2) (8 * k + 1) then 1 else 0) := by
      conv_lhs => rw [show 8 * k + 2 = (8 * k + 1) + 1 by ring]
      rw [Nat.count_succ]
    have d1 : Nat.count (fun j : ℕ => j % 8 = 0 ∨ j % 8 = 2) (8 * k + 1) = Nat.count (fun j : ℕ => j % 8 = 0 ∨ j % 8 = 2) (8 * k) + (if (fun j : ℕ => j % 8 = 0 ∨ j % 8 = 2) (8 * k) then 1 else 0) := by
      conv_lhs => rw [show 8 * k + 1 = (8 * k) + 1 by ring]
      rw [Nat.count_succ]
    rw [d2, d1, hcount k]
    simp [p0, p1]
  have hnth_even : ∀ k : ℕ, Nat.nth (fun j : ℕ => j % 8 = 0 ∨ j % 8 = 2) (2 * k) = 8 * k := by
    intro k
    conv_lhs => rw [← hcount k]
    apply Nat.nth_count
    all_goals first
      | exact hinf
      | exact Or.inl (by omega)
  have hnth_odd : ∀ k : ℕ, Nat.nth (fun j : ℕ => j % 8 = 0 ∨ j % 8 = 2) (2 * k + 1) = 8 * k + 2 := by
    intro k
    conv_lhs => rw [← hcount2 k]
    apply Nat.nth_count
    all_goals first
      | exact hinf
      | exact Or.inr (by omega)
  have ha0 : P12586353145580073766.a 0 = 3 := by
    have h := SequenceMachineLib.rec_of_lt [(3 : ℤ)] (fun n a => (6 * (n + 1) : ℤ) - a (n - 1) - 5) (n := 0) (by simp)
    simpa [P12586353145580073766.a] using h
  have hstep : ∀ n : ℕ, P12586353145580073766.a (n + 1) = (6 * ((n + 1) + 1) : ℤ) - P12586353145580073766.a n - 5 := by
    intro n
    have h := SequenceMachineLib.rec_of_le [(3 : ℤ)] (fun n a => (6 * (n + 1) : ℤ) - a (n - 1) - 5) (n := n + 1) (by simp)
    simpa [P12586353145580073766.a] using h
  have hpair : ∀ k : ℕ, P12586353145580073766.a (2 * k) = 6 * (k : ℤ) + 3 ∧ P12586353145580073766.a (2 * k + 1) = 6 * (k : ℤ) + 4 := by
    intro k
    induction k with
    | zero =>
        refine ⟨by simp [ha0], ?_⟩
        have hs := hstep 0
        rw [show 2 * 0 + 1 = 0 + 1 by norm_num, hs, ha0]
        norm_num
    | succ k ih =>
        obtain ⟨ih0, ih1⟩ := ih
        have hb2 : P12586353145580073766.a (2 * k + 2) = 6 * (k : ℤ) + 9 := by
          rw [show 2 * k + 2 = (2 * k + 1) + 1 by ring, hstep (2 * k + 1), ih1]
          push_cast
          ring
        have hb3 : P12586353145580073766.a (2 * k + 3) = 6 * (k : ℤ) + 10 := by
          rw [show 2 * k + 3 = (2 * k + 2) + 1 by ring, hstep (2 * k + 2), hb2]
          push_cast
          ring
        refine ⟨?_, ?_⟩
        · rw [show 2 * (k + 1) = 2 * k + 2 by ring, hb2]
          push_cast
          ring
        · rw [show 2 * (k + 1) + 1 = 2 * k + 3 by ring, hb3]
          push_cast
          ring
  intro n
  simp only [P2925613817990034658.a, SequenceMachineLib.memo_apply, hfun, SequenceMachineLib.nth_eq]
  have hrhs : A047230 (n + 1) = P12586353145580073766.a n := by
    simp [A047230]
  rw [hrhs]
  rcases Nat.even_or_odd n with hev | hod
  · obtain ⟨k, hk⟩ := hev
    have hkn : n = 2 * k := by omega
    subst hkn
    have hf8 : P2925613817990034658.f1 (8 * k) = 8 * k + 5 := by
      simpa using hf0 k
    rw [hnth_even k, hf8, (hpair k).1]
    push_cast
    ring
  · obtain ⟨k, hk⟩ := hod
    subst hk
    rw [hnth_odd k, hf2 k, (hpair k).2]
    push_cast
    ring
