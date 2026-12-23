import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `record[(n+3)/(n%6)!]` -/
theorem A047230.P10242552726893800349.correct : A047230.P10242552726893800349.Spec := by
  have hf1_res : ∀ j, j % 6 = 0 ∨ j % 6 = 1 →
      A047230.P10242552726893800349.f1 j = (j : ℚ) + 3 := by
    intro j hj
    rcases hj with hj | hj <;> simp [A047230.P10242552726893800349.f1, hj]
  have hf1_le : ∀ l, A047230.P10242552726893800349.f1 l ≤ (l : ℚ) + 3 := by
    intro l
    have hfact : (1 : ℚ) ≤ (Nat.factorial (l % 6) : ℚ) := by
      exact_mod_cast Nat.factorial_pos _
    simp only [A047230.P10242552726893800349.f1, SequenceMachineLib.memo_apply]
    exact div_le_self (by positivity) hfact
  have hrec_iff : ∀ j, (∀ l < j, A047230.P10242552726893800349.f1 l <
        A047230.P10242552726893800349.f1 j) ↔ j % 6 = 0 ∨ j % 6 = 1 := by
    intro j
    constructor
    · intro hrec
      by_contra hjnot
      have hj0 : j % 6 ≠ 0 := fun h => hjnot (Or.inl h)
      have hj1 : j % 6 ≠ 1 := fun h => hjnot (Or.inr h)
      have hr2 : 2 ≤ j % 6 := by omega
      have hr5 : j % 6 ≤ 5 := by omega
      have hfact2 : 2 ≤ Nat.factorial (j % 6) := by
        have hcases : j % 6 = 2 ∨ j % 6 = 3 ∨ j % 6 = 4 ∨ j % 6 = 5 := by omega
        rcases hcases with h | h | h | h <;> rw [h] <;> decide
      have hf_j_le : A047230.P10242552726893800349.f1 j ≤ ((j : ℚ) + 3) / 2 := by
        simp only [A047230.P10242552726893800349.f1, SequenceMachineLib.memo_apply]
        gcongr
        exact_mod_cast hfact2
      have hdecomp_j : j = 6 * (j / 6) + j % 6 := by omega
      have hl_lt : 6 * (j / 6) + 1 < j := by omega
      have hl_mod : (6 * (j / 6) + 1) % 6 = 1 := by omega
      have hlt := hrec (6 * (j / 6) + 1) hl_lt
      rw [hf1_res _ (Or.inr hl_mod)] at hlt
      have hcast_j : (j : ℚ) = 6 * ((j / 6 : ℕ) : ℚ) + ((j % 6 : ℕ) : ℚ) := by
        have h := congrArg (fun x : ℕ => (x : ℚ)) hdecomp_j
        push_cast at h
        exact h
      have hcast_l : (((6 * (j / 6) + 1 : ℕ) : ℚ) + 3) =
          6 * ((j / 6 : ℕ) : ℚ) + 4 := by
        push_cast
        ring
      have hk0 : (0 : ℚ) ≤ ((j / 6 : ℕ) : ℚ) := by positivity
      have hr_cast : ((j % 6 : ℕ) : ℚ) ≤ 5 := by exact_mod_cast hr5
      have hf_bound : A047230.P10242552726893800349.f1 j ≤
          (((6 * (j / 6) + 1 : ℕ) : ℚ) + 3) := by
        rw [hcast_l]
        have step1 : ((j : ℚ) + 3) / 2 ≤ 6 * ((j / 6 : ℕ) : ℚ) + 4 := by
          rw [hcast_j]
          linarith
        exact le_trans hf_j_le step1
      linarith
    · intro hj l hl
      rw [hf1_res j hj]
      have hle := hf1_le l
      have hlt_cast : (l : ℚ) < (j : ℚ) := by exact_mod_cast hl
      linarith
  have hfun : (fun j => ∀ l < j, A047230.P10242552726893800349.f1 l <
        A047230.P10242552726893800349.f1 j) =
      (fun j => j % 6 = 0 ∨ j % 6 = 1) := by
    funext j
    exact propext (hrec_iff j)
  have hcount_formula : ∀ m, Nat.count (fun j => j % 6 = 0 ∨ j % 6 = 1) m =
      2 * (m / 6) + min (m % 6) 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      have hm_cases : m % 6 = 0 ∨ m % 6 = 1 ∨ m % 6 = 2 ∨ m % 6 = 3 ∨
          m % 6 = 4 ∨ m % 6 = 5 := by omega
      rcases hm_cases with hm | hm | hm | hm | hm | hm <;> simp [hm] <;> omega
  have hcount6 : ∀ k, Nat.count (fun j => j % 6 = 0 ∨ j % 6 = 1) (6 * k) = 2 * k := by
    intro k
    rw [hcount_formula]
    have hd : (6 * k) / 6 = k := by omega
    have hm : (6 * k) % 6 = 0 := by omega
    rw [hd, hm]
    simp
  have hcount6_1 : ∀ k, Nat.count (fun j => j % 6 = 0 ∨ j % 6 = 1) (6 * k + 1) =
      2 * k + 1 := by
    intro k
    rw [hcount_formula]
    have hd : (6 * k + 1) / 6 = k := by omega
    have hm : (6 * k + 1) % 6 = 1 := by omega
    rw [hd, hm]
    simp
  have hunb : ∀ a, ∃ b, a < b ∧ (fun j => j % 6 = 0 ∨ j % 6 = 1) b := by
    intro a
    exact ⟨6 * (a + 1), by omega, Or.inl (by omega)⟩
  have hinf : {j | j % 6 = 0 ∨ j % 6 = 1}.Infinite := by
    intro hfin
    obtain ⟨B, hB⟩ := hfin.bddAbove
    obtain ⟨m, hm1, hm2⟩ := hunb (B + 1)
    have hle : m ≤ B := hB hm2
    omega
  have hnth_even : ∀ k, Nat.nth (fun j => j % 6 = 0 ∨ j % 6 = 1) (2 * k) = 6 * k := by
    intro k
    have hp : (fun j => j % 6 = 0 ∨ j % 6 = 1) (6 * k) := Or.inl (by omega)
    have hc : Nat.count (fun j => j % 6 = 0 ∨ j % 6 = 1) (6 * k) = 2 * k := hcount6 k
    have h1 : Nat.nth (fun j => j % 6 = 0 ∨ j % 6 = 1)
        (Nat.count (fun j => j % 6 = 0 ∨ j % 6 = 1) (6 * k)) = 6 * k := by
      first
        | apply Nat.nth_count <;> assumption
        | apply Nat.nth_count_of_infinite <;> assumption
        | apply Nat.nth_count_of_forall_exists <;> assumption
    rw [hc] at h1
    exact h1
  have hnth_odd : ∀ k, Nat.nth (fun j => j % 6 = 0 ∨ j % 6 = 1) (2 * k + 1) =
      6 * k + 1 := by
    intro k
    have hp : (fun j => j % 6 = 0 ∨ j % 6 = 1) (6 * k + 1) := Or.inr (by omega)
    have hc : Nat.count (fun j => j % 6 = 0 ∨ j % 6 = 1) (6 * k + 1) = 2 * k + 1 :=
      hcount6_1 k
    have h1 : Nat.nth (fun j => j % 6 = 0 ∨ j % 6 = 1)
        (Nat.count (fun j => j % 6 = 0 ∨ j % 6 = 1) (6 * k + 1)) = 6 * k + 1 := by
      first
        | apply Nat.nth_count <;> assumption
        | apply Nat.nth_count_of_infinite <;> assumption
        | apply Nat.nth_count_of_forall_exists <;> assumption
    rw [hc] at h1
    exact h1
  have hb0 : A047230.P12586353145580073766.a 0 = 3 := by
    have h := SequenceMachineLib.rec_of_lt [(3 : ℤ)]
      (fun n a => (6 * (n + 1) : ℤ) - a (n - 1) - 5) (n := 0) (by decide)
    simpa [A047230.P12586353145580073766.a] using h
  have hb_rec : ∀ n, 1 ≤ n → A047230.P12586353145580073766.a n =
      (6 * (n + 1) : ℤ) - A047230.P12586353145580073766.a (n - 1) - 5 := by
    intro n hn
    have hlen : [(3 : ℤ)].length ≤ n := by simpa using hn
    have h := SequenceMachineLib.rec_of_le [(3 : ℤ)]
      (fun n a => (6 * (n + 1) : ℤ) - a (n - 1) - 5) (n := n) hlen
    have hlt : n - 1 < n := by omega
    simp only [A047230.P12586353145580073766.a] at ⊢
    simp only [] at h
    rw [if_pos hlt] at h
    exact h
  have hb1 : A047230.P12586353145580073766.a 1 = 4 := by
    simpa [hb0] using hb_rec 1 (by norm_num)
  have hb_formula : ∀ k, A047230.P12586353145580073766.a (2 * k) = 6 * (k : ℤ) + 3 ∧
      A047230.P12586353145580073766.a (2 * k + 1) = 6 * (k : ℤ) + 4 := by
    intro k
    induction k with
    | zero =>
      constructor
      · simpa using hb0
      · simpa using hb1
    | succ k ih =>
      have hstep_even : A047230.P12586353145580073766.a (2 * k + 2) =
          6 * (k : ℤ) + 9 := by
        have hr := hb_rec (2 * k + 2) (by omega)
        rw [show 2 * k + 2 - 1 = 2 * k + 1 by omega, ih.2] at hr
        rw [hr]
        push_cast
        ring
      have hstep_odd : A047230.P12586353145580073766.a (2 * k + 3) =
          6 * (k : ℤ) + 10 := by
        have hr := hb_rec (2 * k + 3) (by omega)
        rw [show 2 * k + 3 - 1 = 2 * k + 2 by omega, hstep_even] at hr
        rw [hr]
        push_cast
        ring
      constructor
      · have e : 2 * (k + 1) = 2 * k + 2 := by ring
        rw [e, hstep_even]
        push_cast
        ring
      · have e : 2 * (k + 1) + 1 = 2 * k + 3 := by ring
        rw [e, hstep_odd]
        push_cast
        ring
  intro n
  have hpar : (∃ k, n = 2 * k) ∨ (∃ k, n = 2 * k + 1) := by
    rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with hm | hm
    · exact Or.inl ⟨n / 2, by omega⟩
    · exact Or.inr ⟨n / 2, by omega⟩
  rcases hpar with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hlhs : A047230.P10242552726893800349.a (2 * k) = 6 * (k : ℚ) + 3 := by
      simp only [A047230.P10242552726893800349.a, SequenceMachineLib.memo_apply,
        SequenceMachineLib.nth_eq, hfun, hnth_even k]
      rw [hf1_res (6 * k) (Or.inl (by omega))]
      push_cast
      ring
    have hrhs : (A047230 (2 * k + 1) : ℚ) = 6 * (k : ℚ) + 3 := by
      have h1 : A047230 (2 * k + 1) = A047230.P12586353145580073766.a (2 * k) := by
        simp [A047230]
      rw [h1, (hb_formula k).1]
      push_cast
      ring
    rw [hlhs, hrhs]
  · have hlhs : A047230.P10242552726893800349.a (2 * k + 1) = 6 * (k : ℚ) + 4 := by
      simp only [A047230.P10242552726893800349.a, SequenceMachineLib.memo_apply,
        SequenceMachineLib.nth_eq, hfun, hnth_odd k]
      rw [hf1_res (6 * k + 1) (Or.inr (by omega))]
      push_cast
      ring
    have hrhs : (A047230 (2 * k + 1 + 1) : ℚ) = 6 * (k : ℚ) + 4 := by
      have h1 : A047230 (2 * k + 1 + 1) = A047230.P12586353145580073766.a (2 * k + 1) := by
        simp [A047230]
      rw [h1, (hb_formula k).2]
      push_cast
      ring
    rw [hlhs, hrhs]
