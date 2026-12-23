import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `record[n+2-(n%5)!]` -/
theorem A047216.P2188643801912517271.correct : A047216.P2188643801912517271.Spec := by
  have hf_eq : ∀ j, P2188643801912517271.f1 j = (j : ℤ) + 2 - (Nat.factorial (j % 5) : ℤ) := by
    intro j
    simp only [P2188643801912517271.f1, SequenceMachineLib.memo_apply]
  have hf01 : ∀ j, j % 5 = 0 ∨ j % 5 = 1 → P2188643801912517271.f1 j = (j : ℤ) + 1 := by
    intro j hj
    rw [hf_eq j]
    have hfact : Nat.factorial (j % 5) = 1 := by
      rcases hj with h | h <;> simp [h]
    rw [hfact]
    push_cast
    ring
  have hf2 : ∀ j, j % 5 = 2 → P2188643801912517271.f1 j = (j : ℤ) := by
    intro j hj
    rw [hf_eq j, hj]
    have hfact : Nat.factorial 2 = 2 := by decide
    rw [hfact]
    push_cast
    ring
  have hf3 : ∀ j, j % 5 = 3 → P2188643801912517271.f1 j = (j : ℤ) - 4 := by
    intro j hj
    rw [hf_eq j, hj]
    have hfact : Nat.factorial 3 = 6 := by decide
    rw [hfact]
    push_cast
    ring
  have hf4 : ∀ j, j % 5 = 4 → P2188643801912517271.f1 j = (j : ℤ) - 22 := by
    intro j hj
    rw [hf_eq j, hj]
    have hfact : Nat.factorial 4 = 24 := by decide
    rw [hfact]
    push_cast
    ring
  have hf_ub : ∀ l, P2188643801912517271.f1 l ≤ (l : ℤ) + 1 := by
    intro l
    rw [hf_eq l]
    have hpos : (1 : ℤ) ≤ (Nat.factorial (l % 5) : ℤ) := by
      exact_mod_cast Nat.factorial_pos (l % 5)
    omega
  have hrec_iff : ∀ j, (∀ l < j, P2188643801912517271.f1 l < P2188643801912517271.f1 j) ↔ j % 5 = 0 ∨ j % 5 = 1 := by
    intro j
    constructor
    · intro hrec
      have hlt5 : j % 5 < 5 := Nat.mod_lt j (by norm_num)
      have hcases : j % 5 = 0 ∨ j % 5 = 1 ∨ j % 5 = 2 ∨ j % 5 = 3 ∨ j % 5 = 4 := by omega
      rcases hcases with h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exfalso
        have hlt := hrec (j - 1) (by omega)
        have hm : (j - 1) % 5 = 1 := by omega
        rw [hf01 _ (Or.inr hm), hf2 j h] at hlt
        have hcast : ((j - 1 : ℕ) : ℤ) = (j : ℤ) - 1 := by omega
        omega
      · exfalso
        have hlt := hrec (j - 3) (by omega)
        have hm : (j - 3) % 5 = 0 := by omega
        rw [hf01 _ (Or.inl hm), hf3 j h] at hlt
        have hcast : ((j - 3 : ℕ) : ℤ) = (j : ℤ) - 3 := by omega
        omega
      · exfalso
        have hlt := hrec (j - 4) (by omega)
        have hm : (j - 4) % 5 = 0 := by omega
        rw [hf01 _ (Or.inl hm), hf4 j h] at hlt
        have hcast : ((j - 4 : ℕ) : ℤ) = (j : ℤ) - 4 := by omega
        omega
    · intro hj l hl
      rw [hf01 j hj]
      have hub := hf_ub l
      have hlt : (l : ℤ) < (j : ℤ) := by exact_mod_cast hl
      omega
  have hfun : (fun j => ∀ l < j, P2188643801912517271.f1 l < P2188643801912517271.f1 j) = (fun j => j % 5 = 0 ∨ j % 5 = 1) := by
    funext j
    exact propext (hrec_iff j)
  have hg_pred : ∀ n, (5 * (n / 2) + n % 2) % 5 = 0 ∨ (5 * (n / 2) + n % 2) % 5 = 1 := by
    intro n
    have h2 : n % 2 = 0 ∨ n % 2 = 1 := by
      have hlt : n % 2 < 2 := Nat.mod_lt n (by norm_num)
      omega
    rcases h2 with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hcount5 : ∀ k, Nat.count (fun j => j % 5 = 0 ∨ j % 5 = 1) (5 * k) = 2 * k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have e : 5 * (k + 1) = 5 * k + 5 := by ring
      rw [e, Nat.count_succ, Nat.count_succ, Nat.count_succ, Nat.count_succ, Nat.count_succ, ih]
      have m0 : (5 * k) % 5 = 0 := by omega
      have m1 : (5 * k + 1) % 5 = 1 := by omega
      have m2 : (5 * k + 2) % 5 = 2 := by omega
      have m3 : (5 * k + 3) % 5 = 3 := by omega
      have m4 : (5 * k + 4) % 5 = 4 := by omega
      simp [m0, m1, m2, m3, m4] <;> omega
  have hcount5_1 : ∀ k, Nat.count (fun j => j % 5 = 0 ∨ j % 5 = 1) (5 * k + 1) = 2 * k + 1 := by
    intro k
    rw [Nat.count_succ, hcount5 k]
    have hm : (5 * k) % 5 = 0 := by omega
    simp [hm]
  have hunb : ∀ a, ∃ b, a < b ∧ (b % 5 = 0 ∨ b % 5 = 1) := by
    intro a
    exact ⟨5 * (a + 1), by omega, Or.inl (by omega)⟩
  have hinf : {j | j % 5 = 0 ∨ j % 5 = 1}.Infinite := by
    intro hfin
    obtain ⟨B, hB⟩ := hfin.bddAbove
    obtain ⟨m, hm1, hm2⟩ := hunb (B + 1)
    have hle : m ≤ B := hB hm2
    omega
  have hnth : ∀ n, Nat.nth (fun j => j % 5 = 0 ∨ j % 5 = 1) n = 5 * (n / 2) + n % 2 := by
    intro n
    have hcases : n % 2 = 0 ∨ n % 2 = 1 := by
      have hlt : n % 2 < 2 := Nat.mod_lt n (by norm_num)
      omega
    have hpb : (fun j => j % 5 = 0 ∨ j % 5 = 1) (5 * (n / 2) + n % 2) := hg_pred n
    have hcb : Nat.count (fun j => j % 5 = 0 ∨ j % 5 = 1) (5 * (n / 2) + n % 2) = n := by
      rcases hcases with h | h
      · rw [h, Nat.add_zero, hcount5]
        omega
      · rw [h, hcount5_1]
        omega
    have h1 : Nat.nth (fun j => j % 5 = 0 ∨ j % 5 = 1) (Nat.count (fun j => j % 5 = 0 ∨ j % 5 = 1) (5 * (n / 2) + n % 2)) = 5 * (n / 2) + n % 2 := by
      first
        | apply Nat.nth_count <;> assumption
        | apply Nat.nth_count_of_infinite <;> assumption
        | apply Nat.nth_count_of_forall_exists <;> assumption
    rw [hcb] at h1
    exact h1
  have hb0 : A047216.P8081485729369326129.a 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt [(1 : ℤ)] (fun n a => (5 * (n + 1) : ℤ) - a (n - 1) - 7) (n := 0) (by simp)
    simpa [A047216.P8081485729369326129.a] using h
  have hb_rec : ∀ n, 1 ≤ n → A047216.P8081485729369326129.a n = 5 * ((n : ℤ) + 1) - A047216.P8081485729369326129.a (n - 1) - 7 := by
    intro n hn
    have hlt : n - 1 < n := by omega
    have h := SequenceMachineLib.rec_of_le [(1 : ℤ)] (fun n a => (5 * (n + 1) : ℤ) - a (n - 1) - 7) (n := n) (by simpa using hn)
    simpa [A047216.P8081485729369326129.a, hlt] using h
  have hb1 : A047216.P8081485729369326129.a 1 = 2 := by
    simpa [hb0] using hb_rec 1 (by norm_num)
  have hTsucc : ∀ m, (((5 * ((m + 1) / 2) + (m + 1) % 2 : ℕ) : ℤ) + 1) + (((5 * (m / 2) + m % 2 : ℕ) : ℤ) + 1) = 5 * ((m : ℤ) + 2) - 7 := by
    intro m
    push_cast
    omega
  have hb_eq : ∀ n, A047216.P8081485729369326129.a n = (((5 * (n / 2) + n % 2 : ℕ) : ℤ) + 1) := by
    have hpair : ∀ n, A047216.P8081485729369326129.a n = (((5 * (n / 2) + n % 2 : ℕ) : ℤ) + 1) ∧ A047216.P8081485729369326129.a (n + 1) = (((5 * ((n + 1) / 2) + (n + 1) % 2 : ℕ) : ℤ) + 1) := by
      intro n
      induction n with
      | zero => simp [hb0, hb1]
      | succ n ih =>
        refine ⟨ih.2, ?_⟩
        show A047216.P8081485729369326129.a (n + 2) = (((5 * ((n + 2) / 2) + (n + 2) % 2 : ℕ) : ℤ) + 1)
        have hrec := hb_rec (n + 2) (by omega)
        have e1 : n + 2 - 1 = n + 1 := rfl
        rw [e1] at hrec
        have hT := hTsucc (n + 1)
        have e2 : (n + 1) + 1 = n + 2 := rfl
        rw [e2] at hT
        rw [hrec, ih.2]
        omega
    intro n
    exact (hpair n).1
  have ha : ∀ n, P2188643801912517271.a n = (((5 * (n / 2) + n % 2 : ℕ) : ℤ) + 1) := by
    intro n
    simp only [P2188643801912517271.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq]
    rw [hfun, hnth n, hf01 _ (hg_pred n)]
  intro n
  have hrhs : A047216 (n + 1) = A047216.P8081485729369326129.a n := by
    simp only [A047216, Nat.add_sub_cancel]
  rw [hrhs, hb_eq n, ha n]
