import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[abs(a(n-3))]` with `a(0)=1, a(1)=2, a(2)=3, a(3)=2` -/
theorem A047282.P4367064584934732260.correct : A047282.P4367064584934732260.Spec := by
  have hf0 : P4367064584934732260.f1 0 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [1, 2, 3, 2]
      (fun n f1 => f1 (n - 3)) (n := 0) (by decide)
    simpa [P4367064584934732260.f1] using h
  have hf1 : P4367064584934732260.f1 1 = 2 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [1, 2, 3, 2]
      (fun n f1 => f1 (n - 3)) (n := 1) (by decide)
    simpa [P4367064584934732260.f1] using h
  have hf2 : P4367064584934732260.f1 2 = 3 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [1, 2, 3, 2]
      (fun n f1 => f1 (n - 3)) (n := 2) (by decide)
    simpa [P4367064584934732260.f1] using h
  have hf3 : P4367064584934732260.f1 3 = 2 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℕ) [1, 2, 3, 2]
      (fun n f1 => f1 (n - 3)) (n := 3) (by decide)
    simpa [P4367064584934732260.f1] using h
  have hfrec : ∀ m, 4 ≤ m → P4367064584934732260.f1 m =
      P4367064584934732260.f1 (m - 3) := by
    intro m hm
    have h := SequenceMachineLib.rec_of_le (α := ℕ) [1, 2, 3, 2]
      (fun n f1 => f1 (n - 3)) (n := m) (by simpa using hm)
    have hlt : m - 3 < m := by omega
    simpa [P4367064584934732260.f1, hlt] using h
  have hfstep : ∀ m, 1 ≤ m → P4367064584934732260.f1 (m + 3) =
      P4367064584934732260.f1 m := by
    intro m hm
    have h := hfrec (m + 3) (by omega)
    rwa [show m + 3 - 3 = m by omega] at h
  have hper : ∀ k r, 1 ≤ r → P4367064584934732260.f1 (r + 3 * k) =
      P4367064584934732260.f1 r := by
    intro k
    induction k with
    | zero =>
        intro r hr
        simp
    | succ k ih =>
        intro r hr
        rw [show r + 3 * (k + 1) = (r + 3 * k) + 3 by ring,
          hfstep (r + 3 * k) (by omega), ih r hr]
  have hfform : ∀ n, 1 ≤ n → P4367064584934732260.f1 n =
      if n % 3 = 2 then 3 else 2 := by
    intro n hn
    have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases hmod with h0 | h1 | h2
    · have hfn : P4367064584934732260.f1 n = 2 := by
        have hn_eq : n = 3 + 3 * ((n - 3) / 3) := by omega
        nth_rewrite 1 [hn_eq]
        rw [hper ((n - 3) / 3) 3 (by norm_num), hf3]
      rw [hfn]
      simp [h0]
    · have hfn : P4367064584934732260.f1 n = 2 := by
        have hn_eq : n = 1 + 3 * ((n - 1) / 3) := by omega
        nth_rewrite 1 [hn_eq]
        rw [hper ((n - 1) / 3) 1 (by norm_num), hf1]
      rw [hfn]
      simp [h1]
    · have hfn : P4367064584934732260.f1 n = 3 := by
        have hn_eq : n = 2 + 3 * ((n - 2) / 3) := by omega
        nth_rewrite 1 [hn_eq]
        rw [hper ((n - 2) / 3) 2 (by norm_num), hf2]
      rw [hfn]
      simp [h2]
  have hsum : ∀ n, (∑ j ∈ Finset.range (n + 1), P4367064584934732260.f1 j) =
      2 * n + 1 + (n + 1) / 3 := by
    intro n
    induction n with
    | zero => simp [hf0]
    | succ n ih =>
        rw [Finset.sum_range_succ, ih, hfform (n + 1) (by omega)]
        by_cases hc : (n + 1) % 3 = 2
        · rw [if_pos hc]; omega
        · rw [if_neg hc]; omega
  have hfloor : ∀ m : ℕ, ⌊(((m + 1 : ℕ) : ℚ) / 3)⌋ = (((m + 1) / 3 : ℕ) : ℤ) := by
    intro m
    rw [Int.floor_eq_iff]
    constructor
    · rw [le_div_iff₀ (show (0 : ℚ) < 3 by norm_num)]
      have h1 : ((m + 1) / 3) * 3 ≤ m + 1 := by omega
      exact_mod_cast h1
    · rw [div_lt_iff₀ (show (0 : ℚ) < 3 by norm_num)]
      have h2 : m + 1 < (((m + 1) / 3) + 1) * 3 := by omega
      exact_mod_cast h2
  have hR : ∀ n, A047282 (n + 1) =
      2 * (n : ℤ) + 1 + ⌊(((n + 1 : ℕ) : ℚ) / 3)⌋ := by
    intro n
    show A047282.P12566216436458773350.a n = _
    simp only [A047282.P12566216436458773350.a,
      SequenceMachineLib.memo_apply]
    push_cast
    ring
  intro n
  rw [hR n, hfloor n]
  have ha : P4367064584934732260.a n =
      ∑ j ∈ Finset.range (n + 1), P4367064584934732260.f1 j := rfl
  rw [ha, hsum n]
  push_cast
  ring
