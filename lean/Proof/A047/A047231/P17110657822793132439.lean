import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `Δ[round((1/3-n)²)]` -/
theorem A047231.P17110657822793132439.correct : A047231.P17110657822793132439.Spec := by
  intro n
  have hf0 : ∀ m : ℕ, P17110657822793132439.f1 (3 * m) = 9 * (m : ℤ) ^ 2 - 2 * (m : ℤ) := by
    intro m
    have hexp : (((1 : ℚ) / 3 - (((3 * m : ℕ) : ℚ))) ^ 2 + 1 / 2) = (((9 * (m : ℤ) ^ 2 - 2 * (m : ℤ)) : ℤ) : ℚ) + 11 / 18 := by
      push_cast
      ring
    simp only [P17110657822793132439.f1, SequenceMachineLib.memo_apply]
    unfold SequenceMachineLib.roundAway
    rw [if_pos (sq_nonneg _), hexp, Int.floor_eq_iff]
    constructor <;> linarith
  have hf1 : ∀ m : ℕ, P17110657822793132439.f1 (3 * m + 1) = 9 * (m : ℤ) ^ 2 + 4 * (m : ℤ) := by
    intro m
    have hexp : (((1 : ℚ) / 3 - (((3 * m + 1 : ℕ) : ℚ))) ^ 2 + 1 / 2) = (((9 * (m : ℤ) ^ 2 + 4 * (m : ℤ)) : ℤ) : ℚ) + 17 / 18 := by
      push_cast
      ring
    simp only [P17110657822793132439.f1, SequenceMachineLib.memo_apply]
    unfold SequenceMachineLib.roundAway
    rw [if_pos (sq_nonneg _), hexp, Int.floor_eq_iff]
    constructor <;> linarith
  have hf2 : ∀ m : ℕ, P17110657822793132439.f1 (3 * m + 2) = 9 * (m : ℤ) ^ 2 + 10 * (m : ℤ) + 3 := by
    intro m
    have hexp : (((1 : ℚ) / 3 - (((3 * m + 2 : ℕ) : ℚ))) ^ 2 + 1 / 2) = (((9 * (m : ℤ) ^ 2 + 10 * (m : ℤ) + 3) : ℤ) : ℚ) + 5 / 18 := by
      push_cast
      ring
    simp only [P17110657822793132439.f1, SequenceMachineLib.memo_apply]
    unfold SequenceMachineLib.roundAway
    rw [if_pos (sq_nonneg _), hexp, Int.floor_eq_iff]
    constructor <;> linarith
  have ha0 : ∀ m : ℕ, P17110657822793132439.a (3 * m) = 6 * (m : ℤ) := by
    intro m
    simp only [P17110657822793132439.a, SequenceMachineLib.memo_apply]
    rw [hf1 m, hf0 m]
    ring
  have ha1 : ∀ m : ℕ, P17110657822793132439.a (3 * m + 1) = 6 * (m : ℤ) + 3 := by
    intro m
    simp only [P17110657822793132439.a, SequenceMachineLib.memo_apply]
    rw [show 3 * m + 1 + 1 = 3 * m + 2 by ring, hf2 m, hf1 m]
    ring
  have ha2 : ∀ m : ℕ, P17110657822793132439.a (3 * m + 2) = 6 * (m : ℤ) + 4 := by
    intro m
    simp only [P17110657822793132439.a, SequenceMachineLib.memo_apply]
    rw [show 3 * m + 2 + 1 = 3 * (m + 1) by ring, hf0 (m + 1), hf2 m]
    push_cast
    ring
  have hb0 : A047231.P5841339266927411318.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 3, 4, 6] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by norm_num)
    simpa [A047231.P5841339266927411318.a] using h
  have hb1 : A047231.P5841339266927411318.a 1 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 3, 4, 6] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by norm_num)
    simpa [A047231.P5841339266927411318.a] using h
  have hb2 : A047231.P5841339266927411318.a 2 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 3, 4, 6] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by norm_num)
    simpa [A047231.P5841339266927411318.a] using h
  have hb3 : A047231.P5841339266927411318.a 3 = 6 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 3, 4, 6] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by norm_num)
    simpa [A047231.P5841339266927411318.a] using h
  have key : ∀ N n : ℕ, n ≤ N → A047231.P5841339266927411318.a n = P17110657822793132439.a n := by
    intro N
    induction N with
    | zero =>
      intro n hn
      have hn0 : n = 0 := by omega
      subst hn0
      rw [hb0]
      simpa using (ha0 0).symm
    | succ N ih =>
      intro n hn
      by_cases hlt : n < 4
      · interval_cases n
        · rw [hb0]
          simpa using (ha0 0).symm
        · rw [hb1]
          simpa using (ha1 0).symm
        · rw [hb2]
          simpa using (ha2 0).symm
        · rw [hb3]
          simpa using (ha0 1).symm
      · have hn4 : 4 ≤ n := by omega
        have hrec : A047231.P5841339266927411318.a n = A047231.P5841339266927411318.a (n - 1) + A047231.P5841339266927411318.a (n - 3) - A047231.P5841339266927411318.a (n - 4) := by
          have h := SequenceMachineLib.rec_of_le ([0, 3, 4, 6] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := n) (by simpa using hn4)
          have e1 : n - 1 < n := by omega
          have e3 : n - 3 < n := by omega
          have e4 : n - 4 < n := by omega
          simpa [A047231.P5841339266927411318.a, e1, e3, e4] using h
        have ih1 := ih (n - 1) (by omega)
        have ih3 := ih (n - 3) (by omega)
        have ih4 := ih (n - 4) (by omega)
        rw [hrec, ih1, ih3, ih4]
        have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
        rcases hmod with h0 | h1 | h2
        · obtain ⟨k, hk⟩ : ∃ k, n = 3 * (k + 2) := ⟨n / 3 - 2, by omega⟩
          have e1 : n - 1 = 3 * (k + 1) + 2 := by omega
          have e3 : n - 3 = 3 * (k + 1) := by omega
          have e4 : n - 4 = 3 * k + 2 := by omega
          rw [e1, e3, e4, hk, ha2 (k + 1), ha0 (k + 1), ha2 k, ha0 (k + 2)]
          push_cast
          ring
        · obtain ⟨k, hk⟩ : ∃ k, n = 3 * (k + 1) + 1 := ⟨n / 3 - 1, by omega⟩
          have e1 : n - 1 = 3 * (k + 1) := by omega
          have e3 : n - 3 = 3 * k + 1 := by omega
          have e4 : n - 4 = 3 * k := by omega
          rw [e1, e3, e4, hk, ha0 (k + 1), ha1 k, ha0 k, ha1 (k + 1)]
          push_cast
          ring
        · obtain ⟨k, hk⟩ : ∃ k, n = 3 * (k + 1) + 2 := ⟨n / 3 - 1, by omega⟩
          have e1 : n - 1 = 3 * (k + 1) + 1 := by omega
          have e3 : n - 3 = 3 * k + 2 := by omega
          have e4 : n - 4 = 3 * k + 1 := by omega
          rw [e1, e3, e4, hk, ha1 (k + 1), ha2 k, ha1 k, ha2 (k + 1)]
          push_cast
          ring
  have hfinal := key n n (by omega)
  simpa [A047231] using hfinal.symm
