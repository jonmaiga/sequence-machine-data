import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `record[n+1-(4*n)%7]` -/
theorem A047338.P14413974405596455605.correct : A047338.P14413974405596455605.Spec := by
  intro n
  have hf : ∀ m : ℕ, A047338.P14413974405596455605.f1 m = (m : ℤ) + 1 - ((4 * m % 7 : ℕ) : ℤ) := by
    intro m
    simp only [A047338.P14413974405596455605.f1, SequenceMachineLib.memo_apply]
  have hf_val : ∀ (m c : ℕ), 4 * m % 7 = c → A047338.P14413974405596455605.f1 m = (m : ℤ) + 1 - (c : ℤ) := by
    intro m c hc
    rw [hf m, hc]
  have hf_ub : ∀ m : ℕ, A047338.P14413974405596455605.f1 m ≤ (m : ℤ) + 1 := by
    intro m
    rw [hf m]
    have hnn : (0 : ℤ) ≤ ((4 * m % 7 : ℕ) : ℤ) := by exact_mod_cast Nat.zero_le _
    omega
  have hP : ∀ j : ℕ, (∀ l < j, A047338.P14413974405596455605.f1 l < A047338.P14413974405596455605.f1 j) ↔ (j % 7 = 0 ∨ j % 7 = 2 ∨ j % 7 = 4 ∨ j % 7 = 6) := by
    intro j
    constructor
    · intro hj
      have hlt7 : j % 7 < 7 := Nat.mod_lt j (by norm_num)
      have hor : j % 7 = 0 ∨ j % 7 = 1 ∨ j % 7 = 2 ∨ j % 7 = 3 ∨ j % 7 = 4 ∨ j % 7 = 5 ∨ j % 7 = 6 := by omega
      rcases hor with h | h | h | h | h | h | h
      · exact Or.inl h
      · exfalso
        have hlt := hj (j - 1) (by omega)
        have hv1 := hf_val (j - 1) 0 (by omega)
        have hv2 := hf_val j 4 (by omega)
        rw [hv1, hv2] at hlt
        have hc : ((j - 1 : ℕ) : ℤ) = (j : ℤ) - 1 := by omega
        rw [hc] at hlt
        omega
      · exact Or.inr (Or.inl h)
      · exfalso
        have hlt := hj (j - 1) (by omega)
        have hv1 := hf_val (j - 1) 1 (by omega)
        have hv2 := hf_val j 5 (by omega)
        rw [hv1, hv2] at hlt
        have hc : ((j - 1 : ℕ) : ℤ) = (j : ℤ) - 1 := by omega
        rw [hc] at hlt
        omega
      · exact Or.inr (Or.inr (Or.inl h))
      · exfalso
        have hlt := hj (j - 1) (by omega)
        have hv1 := hf_val (j - 1) 2 (by omega)
        have hv2 := hf_val j 6 (by omega)
        rw [hv1, hv2] at hlt
        have hc : ((j - 1 : ℕ) : ℤ) = (j : ℤ) - 1 := by omega
        rw [hc] at hlt
        omega
      · exact Or.inr (Or.inr (Or.inr h))
    · intro hj l hl
      rcases hj with h | h | h | h
      · have hvj := hf_val j 0 (by omega)
        rw [hvj]
        have hub := hf_ub l
        have hcast : (l : ℤ) < (j : ℤ) := by exact_mod_cast hl
        omega
      · have hvj := hf_val j 1 (by omega)
        have hor : l = j - 1 ∨ l + 1 ≤ j - 1 := by omega
        rcases hor with rfl | hclose
        · have hv := hf_val (j - 1) 4 (by omega)
          rw [hv, hvj]
          have hc : ((j - 1 : ℕ) : ℤ) = (j : ℤ) - 1 := by omega
          rw [hc]
          omega
        · rw [hvj]
          have hub := hf_ub l
          have hcast : (l : ℤ) + 1 ≤ (j : ℤ) - 1 := by omega
          omega
      · have hvj := hf_val j 2 (by omega)
        have hor : l = j - 1 ∨ l = j - 2 ∨ l + 1 ≤ j - 2 := by omega
        rcases hor with rfl | rfl | hclose
        · have hv := hf_val (j - 1) 5 (by omega)
          rw [hv, hvj]
          have hc : ((j - 1 : ℕ) : ℤ) = (j : ℤ) - 1 := by omega
          rw [hc]
          omega
        · have hv := hf_val (j - 2) 1 (by omega)
          rw [hv, hvj]
          have hc : ((j - 2 : ℕ) : ℤ) = (j : ℤ) - 2 := by omega
          rw [hc]
          omega
        · rw [hvj]
          have hub := hf_ub l
          have hcast : (l : ℤ) + 1 ≤ (j : ℤ) - 2 := by omega
          omega
      · have hvj := hf_val j 3 (by omega)
        have hor : l = j - 1 ∨ l = j - 2 ∨ l = j - 3 ∨ l + 1 ≤ j - 3 := by omega
        rcases hor with rfl | rfl | rfl | hclose
        · have hv := hf_val (j - 1) 6 (by omega)
          rw [hv, hvj]
          have hc : ((j - 1 : ℕ) : ℤ) = (j : ℤ) - 1 := by omega
          rw [hc]
          omega
        · have hv := hf_val (j - 2) 2 (by omega)
          rw [hv, hvj]
          have hc : ((j - 2 : ℕ) : ℤ) = (j : ℤ) - 2 := by omega
          rw [hc]
          omega
        · have hv := hf_val (j - 3) 5 (by omega)
          rw [hv, hvj]
          have hc : ((j - 3 : ℕ) : ℤ) = (j : ℤ) - 3 := by omega
          rw [hc]
          omega
        · rw [hvj]
          have hub := hf_ub l
          have hcast : (l : ℤ) + 1 ≤ (j : ℤ) - 3 := by omega
          omega
  have hQ : ∀ q k : ℕ, k < 7 → ((fun j : ℕ => j % 7 = 0 ∨ j % 7 = 2 ∨ j % 7 = 4 ∨ j % 7 = 6) (7 * q + k) ↔ (k = 0 ∨ k = 2 ∨ k = 4 ∨ k = 6)) := by
    intro q k hk
    have hm : (7 * q + k) % 7 = k := by omega
    simp [hm]
  have hstep2 : ∀ (q e c : ℕ), (e = 0 ∨ e = 2 ∨ e = 4) → Nat.count (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 2 ∨ j % 7 = 4 ∨ j % 7 = 6) (7 * q + e) = c → Nat.count (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 2 ∨ j % 7 = 4 ∨ j % 7 = 6) (7 * q + e + 2) = c + 1 := by
    intro q e c he hc
    have he7 : e < 7 := by rcases he with rfl | rfl | rfl <;> norm_num
    have he17 : e + 1 < 7 := by rcases he with rfl | rfl | rfl <;> norm_num
    have hT : (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 2 ∨ j % 7 = 4 ∨ j % 7 = 6) (7 * q + e) := by
      apply (hQ q e he7).mpr
      rcases he with rfl | rfl | rfl <;> simp
    have hF : ¬ (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 2 ∨ j % 7 = 4 ∨ j % 7 = 6) (7 * q + (e + 1)) := by
      intro hqq
      have hv := (hQ q (e + 1) he17).mp hqq
      rcases he with rfl | rfl | rfl <;> simp at hv
    have hF' : ¬ (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 2 ∨ j % 7 = 4 ∨ j % 7 = 6) (7 * q + e + 1) := hF
    have heq1 : 7 * q + e + 2 = (7 * q + e + 1) + 1 := by ring
    rw [heq1, Nat.count_succ, if_neg hF', Nat.count_succ, if_pos hT, hc, add_zero]
  have hstep_next : ∀ (q c : ℕ), Nat.count (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 2 ∨ j % 7 = 4 ∨ j % 7 = 6) (7 * q + 6) = c → Nat.count (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 2 ∨ j % 7 = 4 ∨ j % 7 = 6) (7 * (q + 1) + 0) = c + 1 := by
    intro q c hc
    have hT : (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 2 ∨ j % 7 = 4 ∨ j % 7 = 6) (7 * q + 6) := by
      apply (hQ q 6 (by norm_num)).mpr
      simp
    have heq : 7 * (q + 1) + 0 = (7 * q + 6) + 1 := by ring
    rw [heq, Nat.count_succ, if_pos hT, hc]
  have hcount : ∀ q : ℕ, Nat.count (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 2 ∨ j % 7 = 4 ∨ j % 7 = 6) (7 * q + 0) = 4 * q ∧ Nat.count (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 2 ∨ j % 7 = 4 ∨ j % 7 = 6) (7 * q + 2) = 4 * q + 1 ∧ Nat.count (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 2 ∨ j % 7 = 4 ∨ j % 7 = 6) (7 * q + 4) = 4 * q + 2 ∧ Nat.count (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 2 ∨ j % 7 = 4 ∨ j % 7 = 6) (7 * q + 6) = 4 * q + 3 := by
    intro q
    induction q with
    | zero =>
      have c0 : Nat.count (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 2 ∨ j % 7 = 4 ∨ j % 7 = 6) (7 * 0 + 0) = 4 * 0 := by simp
      have c2 : Nat.count (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 2 ∨ j % 7 = 4 ∨ j % 7 = 6) (7 * 0 + 2) = 4 * 0 + 1 := by
        have h := hstep2 0 0 (4 * 0) (Or.inl rfl) c0
        rw [show 7 * 0 + 0 + 2 = 7 * 0 + 2 by ring] at h
        omega
      have c4 : Nat.count (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 2 ∨ j % 7 = 4 ∨ j % 7 = 6) (7 * 0 + 4) = 4 * 0 + 2 := by
        have h := hstep2 0 2 (4 * 0 + 1) (Or.inr (Or.inl rfl)) c2
        rw [show 7 * 0 + 2 + 2 = 7 * 0 + 4 by ring] at h
        omega
      have c6 : Nat.count (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 2 ∨ j % 7 = 4 ∨ j % 7 = 6) (7 * 0 + 6) = 4 * 0 + 3 := by
        have h := hstep2 0 4 (4 * 0 + 2) (Or.inr (Or.inr rfl)) c4
        rw [show 7 * 0 + 4 + 2 = 7 * 0 + 6 by ring] at h
        omega
      exact ⟨c0, c2, c4, c6⟩
    | succ q ih =>
      obtain ⟨ih0, ih2, ih4, ih6⟩ := ih
      have c0 : Nat.count (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 2 ∨ j % 7 = 4 ∨ j % 7 = 6) (7 * (q + 1) + 0) = 4 * (q + 1) := by
        have h := hstep_next q (4 * q + 3) ih6
        omega
      have c2 : Nat.count (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 2 ∨ j % 7 = 4 ∨ j % 7 = 6) (7 * (q + 1) + 2) = 4 * (q + 1) + 1 := by
        have h := hstep2 (q + 1) 0 (4 * (q + 1)) (Or.inl rfl) c0
        rw [show 7 * (q + 1) + 0 + 2 = 7 * (q + 1) + 2 by ring] at h
        omega
      have c4 : Nat.count (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 2 ∨ j % 7 = 4 ∨ j % 7 = 6) (7 * (q + 1) + 4) = 4 * (q + 1) + 2 := by
        have h := hstep2 (q + 1) 2 (4 * (q + 1) + 1) (Or.inr (Or.inl rfl)) c2
        rw [show 7 * (q + 1) + 2 + 2 = 7 * (q + 1) + 4 by ring] at h
        omega
      have c6 : Nat.count (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 2 ∨ j % 7 = 4 ∨ j % 7 = 6) (7 * (q + 1) + 6) = 4 * (q + 1) + 3 := by
        have h := hstep2 (q + 1) 4 (4 * (q + 1) + 2) (Or.inr (Or.inr rfl)) c4
        rw [show 7 * (q + 1) + 4 + 2 = 7 * (q + 1) + 6 by ring] at h
        omega
      exact ⟨c0, c2, c4, c6⟩
  have ht4 : n % 4 < 4 := Nat.mod_lt n (by norm_num)
  have hn_eq : n = 4 * (n / 4) + n % 4 := by omega
  have hmem : (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 2 ∨ j % 7 = 4 ∨ j % 7 = 6) (7 * (n / 4) + 2 * (n % 4)) := by
    have hm : (7 * (n / 4) + 2 * (n % 4)) % 7 = 2 * (n % 4) := by omega
    have hor : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases hor with ht | ht | ht | ht <;> simp [hm, ht]
  have hcount_n : Nat.count (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 2 ∨ j % 7 = 4 ∨ j % 7 = 6) (7 * (n / 4) + 2 * (n % 4)) = n := by
    have hc := hcount (n / 4)
    have hor : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases hor with ht | ht | ht | ht
    · have he : 7 * (n / 4) + 2 * (n % 4) = 7 * (n / 4) + 0 := by omega
      rw [he, hc.1]
      omega
    · have he : 7 * (n / 4) + 2 * (n % 4) = 7 * (n / 4) + 2 := by omega
      rw [he, hc.2.1]
      omega
    · have he : 7 * (n / 4) + 2 * (n % 4) = 7 * (n / 4) + 4 := by omega
      rw [he, hc.2.2.1]
      omega
    · have he : 7 * (n / 4) + 2 * (n % 4) = 7 * (n / 4) + 6 := by omega
      rw [he, hc.2.2.2]
      omega
  have hnthQ : Nat.nth (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 2 ∨ j % 7 = 4 ∨ j % 7 = 6) n = 7 * (n / 4) + 2 * (n % 4) := by
    have h : Nat.nth (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 2 ∨ j % 7 = 4 ∨ j % 7 = 6) (Nat.count (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 2 ∨ j % 7 = 4 ∨ j % 7 = 6) (7 * (n / 4) + 2 * (n % 4))) = 7 * (n / 4) + 2 * (n % 4) := Nat.nth_count hmem
    rw [hcount_n] at h
    exact h
  have hnth : Nat.nth (fun j => ∀ l < j, A047338.P14413974405596455605.f1 l < A047338.P14413974405596455605.f1 j) n = 7 * (n / 4) + 2 * (n % 4) := by
    simp only [hP]
    exact hnthQ
  have hfloor : ⌊(n : ℚ) / 4⌋ = ((n / 4 : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff]
    have h1 : 4 * (n / 4) ≤ n := by omega
    have h2 : n < 4 * ((n / 4) + 1) := by omega
    have h1q : (4 : ℚ) * ((n / 4 : ℕ) : ℚ) ≤ (n : ℚ) := by exact_mod_cast h1
    have h2q : (n : ℚ) < (4 : ℚ) * (((n / 4 : ℕ) : ℚ) + 1) := by exact_mod_cast h2
    simp only [Int.cast_natCast]
    constructor <;> linarith
  have hfm : A047338.P14413974405596455605.f1 (7 * (n / 4) + 2 * (n % 4)) = (n : ℤ) + 1 + 3 * ((n / 4 : ℕ) : ℤ) := by
    have h4m : 4 * (7 * (n / 4) + 2 * (n % 4)) % 7 = n % 4 := by omega
    rw [hf _, h4m]
    have hnZ : (n : ℤ) = 4 * ((n / 4 : ℕ) : ℤ) + ((n % 4 : ℕ) : ℤ) := by omega
    have hmZ : (((7 * (n / 4) + 2 * (n % 4)) : ℕ) : ℤ) = 7 * ((n / 4 : ℕ) : ℤ) + 2 * ((n % 4 : ℕ) : ℤ) := by
      simp
    rw [hmZ]
    omega
  have ha : A047338.P14413974405596455605.a n = A047338.P14413974405596455605.f1 (7 * (n / 4) + 2 * (n % 4)) := by
    simp [A047338.P14413974405596455605.a, SequenceMachineLib.nth_eq, hnth]
  have hrhs : A047338 (n + 1) = (n : ℤ) + 1 + 3 * ((n / 4 : ℕ) : ℤ) := by
    simp [A047338, A047338.P6849355561173755493.a, hfloor]
  rw [ha, hfm, hrhs]
