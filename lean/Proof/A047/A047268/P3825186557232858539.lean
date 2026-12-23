import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `record[xor(n, (n+1)²%3)]` -/
theorem A047268.P3825186557232858539.correct : A047268.P3825186557232858539.Spec := by
  have hpow : ∀ n : ℕ, (n + 1) ^ 2 % 3 = if n % 3 = 2 then 0 else 1 := by
    intro n
    have h3 : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases h3 with h | h | h
    · have hm : (n + 1) % 3 = 1 := by omega
      simp [h, pow_two, Nat.mul_mod, hm]
    · have hm : (n + 1) % 3 = 2 := by omega
      simp [h, pow_two, Nat.mul_mod, hm]
    · have hm : (n + 1) % 3 = 0 := by omega
      simp [h, pow_two, Nat.mul_mod, hm]
  have hf : ∀ n : ℕ, P3825186557232858539.f1 n = if n % 3 = 2 then n else Nat.xor n 1 := by
    intro n
    by_cases hn : n % 3 = 2
    · simp [P3825186557232858539.f1, hpow n, hn]
    · simp [P3825186557232858539.f1, hpow n, hn]
  have hx_even : ∀ k : ℕ, Nat.xor (2 * k) 1 = 2 * k + 1 := by
    intro k
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      have hmod1 : (2 * k) % 2 = 0 := by omega
      have hmod2 : (2 * k + 1) % 2 = 1 := by omega
      simp [Nat.testBit_xor, Nat.testBit_zero, Nat.bodd, hmod1, hmod2]
    | succ i =>
      have h1 : Nat.testBit 1 (i + 1) = false := by
        simp [Nat.testBit_succ]
      have h2 : Nat.testBit (2 * k) (i + 1) = Nat.testBit k i := by
        rw [Nat.testBit_succ]
        have hd : (2 * k) / 2 = k := by omega
        rw [hd]
      have h3 : Nat.testBit (2 * k + 1) (i + 1) = Nat.testBit k i := by
        rw [Nat.testBit_succ]
        have hd : (2 * k + 1) / 2 = k := by omega
        rw [hd]
      simp [Nat.testBit_xor, h1, h2, h3]
  have hx_odd : ∀ k : ℕ, Nat.xor (2 * k + 1) 1 = 2 * k := by
    intro k
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      have hmod1 : (2 * k + 1) % 2 = 1 := by omega
      have hmod2 : (2 * k) % 2 = 0 := by omega
      simp [Nat.testBit_xor, Nat.testBit_zero, Nat.bodd, hmod1, hmod2]
      omega
    | succ i =>
      have h1 : Nat.testBit 1 (i + 1) = false := by
        simp [Nat.testBit_succ]
      have h2 : Nat.testBit (2 * k + 1) (i + 1) = Nat.testBit k i := by
        rw [Nat.testBit_succ]
        have hd : (2 * k + 1) / 2 = k := by omega
        rw [hd]
      have h3 : Nat.testBit (2 * k) (i + 1) = Nat.testBit k i := by
        rw [Nat.testBit_succ]
        have hd : (2 * k) / 2 = k := by omega
        rw [hd]
      simp [Nat.testBit_xor, h1, h2, h3]
  have hf_even : ∀ k : ℕ, P3825186557232858539.f1 (2 * k) =
      if k % 3 = 1 then 2 * k else 2 * k + 1 := by
    intro k
    rw [hf]
    by_cases hk : k % 3 = 1
    · have hm : (2 * k) % 3 = 2 := by omega
      rw [if_pos hm, if_pos hk]
    · have hm : ¬ (2 * k) % 3 = 2 := by omega
      rw [if_neg hm, if_neg hk, hx_even k]
  have hf_odd : ∀ k : ℕ, P3825186557232858539.f1 (2 * k + 1) =
      if k % 3 = 2 then 2 * k + 1 else 2 * k := by
    intro k
    rw [hf]
    by_cases hk : k % 3 = 2
    · have hm : (2 * k + 1) % 3 = 2 := by omega
      rw [if_pos hm, if_pos hk]
    · have hm : ¬ (2 * k + 1) % 3 = 2 := by omega
      rw [if_neg hm, if_neg hk, hx_odd k]
  have hf_even_ge : ∀ k : ℕ, 2 * k ≤ P3825186557232858539.f1 (2 * k) := by
    intro k
    rw [hf_even]
    split_ifs <;> omega
  have hf_even_le : ∀ k : ℕ, P3825186557232858539.f1 (2 * k) ≤ 2 * k + 1 := by
    intro k
    rw [hf_even]
    split_ifs <;> omega
  have hf_bound : ∀ n : ℕ, P3825186557232858539.f1 n ≤ n + 1 := by
    intro n
    rw [hf]
    split_ifs with hn
    · omega
    · have hpar : n % 2 = 0 ∨ n % 2 = 1 := by omega
      rcases hpar with hp | hp
      · obtain ⟨k, hk⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
        rw [hk, hx_even]
      · obtain ⟨k, hk⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
        rw [hk, hx_odd]
        omega
  have hodd_le : ∀ k : ℕ, P3825186557232858539.f1 (2 * k + 1) ≤
      P3825186557232858539.f1 (2 * k) := by
    intro k
    rw [hf_odd, hf_even]
    have hm : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases hm with h | h | h <;> simp [h] <;> omega
  have hrec : ∀ j : ℕ, (∀ l < j, P3825186557232858539.f1 l < P3825186557232858539.f1 j) ↔
      j % 2 = 0 := by
    intro j
    constructor
    · intro hj
      have hpar : (∃ k, j = 2 * k) ∨ (∃ k, j = 2 * k + 1) := by
        have h2 : j % 2 = 0 ∨ j % 2 = 1 := by omega
        rcases h2 with hp | hp
        · exact Or.inl ⟨j / 2, by omega⟩
        · exact Or.inr ⟨j / 2, by omega⟩
      rcases hpar with ⟨k, hk⟩ | ⟨k, hk⟩
      · omega
      · exfalso
        have hlt := hj (2 * k) (by omega)
        have hle := hodd_le k
        rw [hk] at hlt
        omega
    · intro hj2
      obtain ⟨k, hk⟩ : ∃ k, j = 2 * k := ⟨j / 2, by omega⟩
      rw [hk]
      intro l hl
      by_cases hlt1 : l + 1 < 2 * k
      · have hb := hf_bound l
        have hge := hf_even_ge k
        omega
      · obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        subst hk'
        have hl_eq : l = 2 * k' + 1 := by omega
        subst hl_eq
        have h1 := hodd_le k'
        have h2 := hf_even_le k'
        have h3 := hf_even_ge (k' + 1)
        omega
  have hcount : ∀ k : ℕ, Nat.count
      (fun j => ∀ l < j, P3825186557232858539.f1 l < P3825186557232858539.f1 j) (2 * k) = k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have step2 : Nat.count
          (fun j => ∀ l < j, P3825186557232858539.f1 l < P3825186557232858539.f1 j) (2 * k + 1) =
          Nat.count
            (fun j => ∀ l < j, P3825186557232858539.f1 l < P3825186557232858539.f1 j) (2 * k) +
          (if (fun j => ∀ l < j, P3825186557232858539.f1 l < P3825186557232858539.f1 j) (2 * k)
            then 1 else 0) := by
        rw [Nat.count_succ]
      have step1 : Nat.count
          (fun j => ∀ l < j, P3825186557232858539.f1 l < P3825186557232858539.f1 j) (2 * (k + 1)) =
          Nat.count
            (fun j => ∀ l < j, P3825186557232858539.f1 l < P3825186557232858539.f1 j) (2 * k + 1) +
          (if (fun j => ∀ l < j, P3825186557232858539.f1 l < P3825186557232858539.f1 j) (2 * k + 1)
            then 1 else 0) := by
        have e : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
        rw [e, Nat.count_succ]
      have hp_even : (fun j => ∀ l < j, P3825186557232858539.f1 l < P3825186557232858539.f1 j)
          (2 * k) := (hrec (2 * k)).mpr (by omega)
      have hp_odd : ¬ (fun j => ∀ l < j, P3825186557232858539.f1 l < P3825186557232858539.f1 j)
          (2 * k + 1) := by
        intro h
        have h2 := (hrec (2 * k + 1)).mp h
        omega
      rw [step1, step2, ih, if_pos hp_even, if_neg hp_odd]
  have hnth : ∀ k : ℕ, Nat.nth
      (fun j => ∀ l < j, P3825186557232858539.f1 l < P3825186557232858539.f1 j) k = 2 * k := by
    intro k
    have hp : (fun j => ∀ l < j, P3825186557232858539.f1 l < P3825186557232858539.f1 j) (2 * k) :=
      (hrec (2 * k)).mpr (by omega)
    have h := @Nat.nth_count (fun j => ∀ l < j, P3825186557232858539.f1 l < P3825186557232858539.f1 j) _ (2 * k) hp
    rw [hcount k] at h
    exact h
  have hb0 : A047268.P1846918975062122750.a 0 = 1 := by
    simp [A047268.P1846918975062122750.a, SequenceMachineLib.rec_of_lt]
  have hb1 : A047268.P1846918975062122750.a 1 = 2 := by
    simp [A047268.P1846918975062122750.a, SequenceMachineLib.rec_of_lt]
  have hb2 : A047268.P1846918975062122750.a 2 = 5 := by
    simp [A047268.P1846918975062122750.a, SequenceMachineLib.rec_of_lt]
  have hb3 : A047268.P1846918975062122750.a 3 = 7 := by
    simp [A047268.P1846918975062122750.a, SequenceMachineLib.rec_of_lt]
  have hmain : ∀ k : ℕ, (P3825186557232858539.f1 (2 * k) : ℤ) =
      A047268.P1846918975062122750.a k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      by_cases hk4 : k < 4
      · interval_cases k <;> rw [hf_even] <;> simp [hb0, hb1, hb2, hb3]
      · have hk4' : 4 ≤ k := by omega
        have hb_rec : A047268.P1846918975062122750.a k =
            A047268.P1846918975062122750.a (k - 1) +
            A047268.P1846918975062122750.a (k - 3) -
            A047268.P1846918975062122750.a (k - 4) := by
          have hlen : ([1, 2, 5, 7] : List ℤ).length ≤ k := by
            simp
            omega
          have hb := SequenceMachineLib.rec_of_le ([1, 2, 5, 7] : List ℤ)
            (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) hlen
          have e1 : k - 1 < k := by omega
          have e3 : k - 3 < k := by omega
          have e4 : k - 4 < k := by omega
          simpa [A047268.P1846918975062122750.a, e1, e3, e4] using hb
        rw [hb_rec, ← ih (k - 1) (by omega), ← ih (k - 3) (by omega),
          ← ih (k - 4) (by omega), hf_even k, hf_even (k - 1), hf_even (k - 3),
          hf_even (k - 4)]
        split_ifs <;> omega
  intro n
  have ha : P3825186557232858539.a n = P3825186557232858539.f1 (2 * n) := by
    simp [P3825186557232858539.a, SequenceMachineLib.nth_eq, hnth n]
  rw [ha]
  have hA : A047268 (n + 1) = A047268.P1846918975062122750.a n := by
    simp [A047268]
  rw [hA]
  exact hmain n
