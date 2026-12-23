import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `record[2*n+1-((n+1)%4)!]` -/
theorem A047394.P1282550712974913145.correct : A047394.P1282550712974913145.Spec := by
  have hf0 : ∀ j : ℕ, j % 4 = 0 → P1282550712974913145.f1 j = 2 * (j : ℤ) := by
    intro j hj
    have hmod : (j + 1) % 4 = 1 := by omega
    have hfact : Nat.factorial ((j + 1) % 4) = 1 := by rw [hmod]; decide
    simp only [P1282550712974913145.f1, SequenceMachineLib.memo_apply, hfact]
    omega
  have hf1 : ∀ j : ℕ, j % 4 = 1 → P1282550712974913145.f1 j = 2 * (j : ℤ) - 1 := by
    intro j hj
    have hmod : (j + 1) % 4 = 2 := by omega
    have hfact : Nat.factorial ((j + 1) % 4) = 2 := by rw [hmod]; decide
    simp only [P1282550712974913145.f1, SequenceMachineLib.memo_apply, hfact]
    omega
  have hf2 : ∀ j : ℕ, j % 4 = 2 → P1282550712974913145.f1 j = 2 * (j : ℤ) - 5 := by
    intro j hj
    have hmod : (j + 1) % 4 = 3 := by omega
    have hfact : Nat.factorial ((j + 1) % 4) = 6 := by rw [hmod]; decide
    simp only [P1282550712974913145.f1, SequenceMachineLib.memo_apply, hfact]
    omega
  have hf3 : ∀ j : ℕ, j % 4 = 3 → P1282550712974913145.f1 j = 2 * (j : ℤ) := by
    intro j hj
    have hmod : (j + 1) % 4 = 0 := by omega
    have hfact : Nat.factorial ((j + 1) % 4) = 1 := by rw [hmod]; decide
    simp only [P1282550712974913145.f1, SequenceMachineLib.memo_apply, hfact]
    omega
  have hf_le : ∀ j : ℕ, P1282550712974913145.f1 j ≤ 2 * (j : ℤ) := by
    intro j
    have hcases : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
    rcases hcases with h | h | h | h
    · rw [hf0 j h]
    · rw [hf1 j h]
      omega
    · rw [hf2 j h]
      omega
    · rw [hf3 j h]
  have hf_ge : ∀ j : ℕ, j % 4 ≠ 2 → 2 * (j : ℤ) - 1 ≤ P1282550712974913145.f1 j := by
    intro j hj
    have hcases : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
    rcases hcases with h | h | h | h
    · rw [hf0 j h]
      omega
    · rw [hf1 j h]
    · exact absurd h hj
    · rw [hf3 j h]
      omega
  have hrec_iff : ∀ j : ℕ, (∀ l < j, P1282550712974913145.f1 l < P1282550712974913145.f1 j) ↔ j % 4 ≠ 2 := by
    intro j
    constructor
    · intro hrec hj2
      have hlt := hrec (j - 1) (by omega)
      have hm1 : (j - 1) % 4 = 1 := by omega
      rw [hf2 j hj2, hf1 (j - 1) hm1] at hlt
      omega
    · intro hj l hl
      have hle := hf_le l
      have hge := hf_ge j hj
      omega
  have hcount_formula : ∀ m : ℕ, Nat.count (fun j => j % 4 ≠ 2) m = m - (m + 1) / 4 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih]
      split_ifs with hif <;> omega
  have hunb : ∀ a : ℕ, ∃ b, a < b ∧ b % 4 ≠ 2 := by
    intro a
    exact ⟨4 * (a + 1), by omega, by omega⟩
  have hinf : {j | j % 4 ≠ 2}.Infinite := by
    intro hfin
    obtain ⟨B, hB⟩ := hfin.bddAbove
    obtain ⟨m, hm1, hm2⟩ := hunb (B + 1)
    have hle : m ≤ B := hB hm2
    omega
  have hnth : ∀ n : ℕ, Nat.nth (fun j => j % 4 ≠ 2) n = n + (n + 1) / 3 := by
    intro n
    have hpb : (n + (n + 1) / 3) % 4 ≠ 2 := by omega
    have hcb : Nat.count (fun j => j % 4 ≠ 2) (n + (n + 1) / 3) = n := by
      rw [hcount_formula]
      omega
    have h1 : Nat.nth (fun j => j % 4 ≠ 2) (Nat.count (fun j => j % 4 ≠ 2) (n + (n + 1) / 3)) = n + (n + 1) / 3 := by
      first
        | apply Nat.nth_count <;> assumption
        | apply Nat.nth_count_of_infinite <;> assumption
        | apply Nat.nth_count_of_forall_exists <;> assumption
    rw [hcb] at h1
    exact h1
  have ha_form : ∀ n : ℕ, P1282550712974913145.a n = 8 * ((n / 3 : ℕ) : ℤ) + 2 * (((n % 3 : ℕ) : ℤ)) ^ 2 - (((n % 3 : ℕ) : ℤ)) := by
    intro n
    have hfun : (fun j => ∀ l < j, P1282550712974913145.f1 l < P1282550712974913145.f1 j) = (fun j => j % 4 ≠ 2) := by
      funext j
      exact propext (hrec_iff j)
    simp only [P1282550712974913145.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq, hfun, hnth n]
    have hcases : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases hcases with h | h | h
    · have hb : (n + (n + 1) / 3) % 4 = 0 := by omega
      rw [hf0 _ hb, h]
      push_cast
      norm_num
      omega
    · have hb : (n + (n + 1) / 3) % 4 = 1 := by omega
      rw [hf1 _ hb, h]
      push_cast
      norm_num
      omega
    · have hb : (n + (n + 1) / 3) % 4 = 3 := by omega
      rw [hf3 _ hb, h]
      push_cast
      norm_num
      omega
  have hrec0 : A047394.P528486563902415208.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 6, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (show (0 : ℕ) < ([0, 1, 6, 8] : List ℤ).length by decide)
    first
      | exact h
      | simpa [A047394.P528486563902415208.a] using h
  have hrec1 : A047394.P528486563902415208.a 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 6, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (show (1 : ℕ) < ([0, 1, 6, 8] : List ℤ).length by decide)
    first
      | exact h
      | simpa [A047394.P528486563902415208.a] using h
  have hrec2 : A047394.P528486563902415208.a 2 = 6 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 6, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (show (2 : ℕ) < ([0, 1, 6, 8] : List ℤ).length by decide)
    first
      | exact h
      | simpa [A047394.P528486563902415208.a] using h
  have hrec3 : A047394.P528486563902415208.a 3 = 8 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 6, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (show (3 : ℕ) < ([0, 1, 6, 8] : List ℤ).length by decide)
    first
      | exact h
      | simpa [A047394.P528486563902415208.a] using h
  have hrec_form : ∀ n : ℕ, A047394.P528486563902415208.a n = 8 * ((n / 3 : ℕ) : ℤ) + 2 * (((n % 3 : ℕ) : ℤ)) ^ 2 - (((n % 3 : ℕ) : ℤ)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn4 : n < 4
      · interval_cases n
        · rw [hrec0]
          norm_num
        · rw [hrec1]
          norm_num
        · rw [hrec2]
          norm_num
        · rw [hrec3]
          norm_num
      · have hn4' : 4 ≤ n := by omega
        have hlen : ([0, 1, 6, 8] : List ℤ).length ≤ n := by
          have hlen4 : ([0, 1, 6, 8] : List ℤ).length = 4 := rfl
          omega
        have hstep : A047394.P528486563902415208.a n = A047394.P528486563902415208.a (n - 1) + A047394.P528486563902415208.a (n - 3) - A047394.P528486563902415208.a (n - 4) := by
          have hle := SequenceMachineLib.rec_of_le ([0, 1, 6, 8] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) hlen
          simp only [A047394.P528486563902415208.a]
          rw [hle]
          dsimp only
          rw [if_pos (show n - 1 < n by omega), if_pos (show n - 3 < n by omega), if_pos (show n - 4 < n by omega)]
        rw [hstep, ih (n - 1) (by omega), ih (n - 3) (by omega), ih (n - 4) (by omega)]
        have hcases : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
        rcases hcases with h | h | h
        · have hm1 : (n - 1) % 3 = 2 := by omega
          have hm3 : (n - 3) % 3 = 0 := by omega
          have hm4 : (n - 4) % 3 = 2 := by omega
          rw [h, hm1, hm3, hm4]
          push_cast
          norm_num
          omega
        · have hm1 : (n - 1) % 3 = 0 := by omega
          have hm3 : (n - 3) % 3 = 1 := by omega
          have hm4 : (n - 4) % 3 = 0 := by omega
          rw [h, hm1, hm3, hm4]
          push_cast
          norm_num
          omega
        · have hm1 : (n - 1) % 3 = 1 := by omega
          have hm3 : (n - 3) % 3 = 2 := by omega
          have hm4 : (n - 4) % 3 = 1 := by omega
          rw [h, hm1, hm3, hm4]
          push_cast
          norm_num
          omega
  intro n
  have htarget : A047394 (n + 1) = A047394.P528486563902415208.a n := by simp [A047394]
  rw [htarget, ha_form n, hrec_form n]
