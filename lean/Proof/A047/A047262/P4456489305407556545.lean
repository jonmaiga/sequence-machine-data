import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `(6*(n+1)-4-(1-(-1)^(n+1))*(-1)^((n+1)*n/2))/4` -/
theorem A047262.P4456489305407556545.correct : A047262.P4456489305407556545.Spec := by
  have heven : ∀ n : ℕ, Even (n * (n + 1)) := by
    intro n
    rcases Nat.even_or_odd n with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact ⟨t * (2 * t + 1), by rw [ht]; ring⟩
    · exact ⟨(2 * t + 1) * (t + 1), by rw [ht]; ring⟩
  have hrpow : ∀ n : ℕ, (-1 : ℝ) ^ (((n + 1) * n : ℚ) / 2 : ℝ) = (-1 : ℝ) ^ (n * (n + 1) / 2) := by
    intro n
    obtain ⟨k, hk⟩ := heven n
    have hk2 : n * (n + 1) / 2 = k := by omega
    have hexp : (((n + 1) * n : ℚ) / 2 : ℝ) = (k : ℝ) := by
      have hcastR : (n : ℝ) * ((n : ℝ) + 1) = (k : ℝ) + (k : ℝ) := by
        exact_mod_cast hk
      push_cast
      linear_combination hcastR / 2
    rw [hexp, hk2]
    simp
  have hb0 : A047262.P17301446676815896594.a 0 = 0 := by
    show SequenceMachineLib.rec [0, 2, 4, 5] (fun n a => a (n - 4) + 6) 0 = 0
    exact SequenceMachineLib.rec_of_lt [0, 2, 4, 5] (fun n a => a (n - 4) + 6) (n := 0) (by decide)
  have hb1 : A047262.P17301446676815896594.a 1 = 2 := by
    show SequenceMachineLib.rec [0, 2, 4, 5] (fun n a => a (n - 4) + 6) 1 = 2
    exact SequenceMachineLib.rec_of_lt [0, 2, 4, 5] (fun n a => a (n - 4) + 6) (n := 1) (by decide)
  have hb2 : A047262.P17301446676815896594.a 2 = 4 := by
    show SequenceMachineLib.rec [0, 2, 4, 5] (fun n a => a (n - 4) + 6) 2 = 4
    exact SequenceMachineLib.rec_of_lt [0, 2, 4, 5] (fun n a => a (n - 4) + 6) (n := 2) (by decide)
  have hb3 : A047262.P17301446676815896594.a 3 = 5 := by
    show SequenceMachineLib.rec [0, 2, 4, 5] (fun n a => a (n - 4) + 6) 3 = 5
    exact SequenceMachineLib.rec_of_lt [0, 2, 4, 5] (fun n a => a (n - 4) + 6) (n := 3) (by decide)
  have hrec : ∀ n : ℕ, 4 ≤ n → A047262.P17301446676815896594.a n = A047262.P17301446676815896594.a (n - 4) + 6 := by
    intro n hn
    show SequenceMachineLib.rec [0, 2, 4, 5] (fun n a => a (n - 4) + 6) n = SequenceMachineLib.rec [0, 2, 4, 5] (fun n a => a (n - 4) + 6) (n - 4) + 6
    rw [SequenceMachineLib.rec_of_le _ _ (by simpa using hn)]
    dsimp only
    rw [if_pos (by omega : n - 4 < n)]
  have hshift : ∀ m : ℕ, A047262.P4456489305407556545.a (m + 4) = A047262.P4456489305407556545.a m + 6 := by
    intro m
    obtain ⟨k, hk⟩ := heven m
    have hmdiv : m * (m + 1) / 2 = k := by omega
    have hexp : (m + 4) * ((m + 4) + 1) = (k + (4 * m + 10)) + (k + (4 * m + 10)) := by
      have h1 : (m + 4) * ((m + 4) + 1) = m * (m + 1) + (8 * m + 20) := by ring
      rw [h1, hk]
      ring
    have h4div : (m + 4) * ((m + 4) + 1) / 2 = k + (4 * m + 10) := by
      rw [hexp]
      omega
    have hpar : (-1 : ℝ) ^ (m + 4 + 1) = (-1 : ℝ) ^ (m + 1) := by
      have e : m + 4 + 1 = (m + 1) + 4 := by ring
      rw [e, pow_add, show ((-1 : ℝ) ^ 4) = 1 by norm_num, mul_one]
    have hsecond : (-1 : ℝ) ^ ((m + 4) * ((m + 4) + 1) / 2) = (-1 : ℝ) ^ (m * (m + 1) / 2) := by
      have hev : (-1 : ℝ) ^ (4 * m + 10) = 1 := by
        have e : 4 * m + 10 = 2 * (2 * m + 5) := by ring
        rw [e, pow_mul, show ((-1 : ℝ) ^ 2) = 1 by norm_num, one_pow]
      rw [h4div, hmdiv, pow_add, hev, mul_one]
    simp only [A047262.P4456489305407556545.a, SequenceMachineLib.memo_apply]
    rw [hrpow (m + 4), hrpow m, hpar, hsecond]
    push_cast
    ring
  have hA : ∀ n : ℕ, (A047262 (n + 1) : ℝ) = (A047262.P17301446676815896594.a n : ℝ) := by
    intro n
    show ((A047262.P17301446676815896594.a (n + 1 - 1) : ℤ) : ℝ) = (A047262.P17301446676815896594.a n : ℝ)
    simp
  have key : ∀ n : ℕ, A047262.P4456489305407556545.a n = (A047262.P17301446676815896594.a n : ℝ) := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n ih
    by_cases hn : n < 4
    · interval_cases n
      · rw [hb0]
        simp only [A047262.P4456489305407556545.a, SequenceMachineLib.memo_apply]
        rw [hrpow 0]
        norm_num
      · rw [hb1]
        simp only [A047262.P4456489305407556545.a, SequenceMachineLib.memo_apply]
        rw [hrpow 1]
        norm_num
      · rw [hb2]
        simp only [A047262.P4456489305407556545.a, SequenceMachineLib.memo_apply]
        rw [hrpow 2]
        norm_num
      · rw [hb3]
        simp only [A047262.P4456489305407556545.a, SequenceMachineLib.memo_apply]
        rw [hrpow 3]
        norm_num
    · push_neg at hn
      obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 4 := ⟨n - 4, by omega⟩
      have ih' := ih m (by omega)
      rw [hshift m, ih']
      have hb : A047262.P17301446676815896594.a (m + 4) = A047262.P17301446676815896594.a m + 6 := by
        have h := hrec (m + 4) (by omega)
        simpa using h
      rw [hb]
      push_cast
      ring
  intro n
  rw [hA n]
  exact key n
