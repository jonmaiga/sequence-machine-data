import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `record[n+2-(2*n)²%7]` -/
theorem A047378.P18121143611687322136.correct : A047378.P18121143611687322136.Spec := by
  have hmod7 : ∀ q k : ℕ, k < 7 → (7 * q + k) % 7 = k := by
    intro q k hk
    omega
  have hmod70 : ∀ q : ℕ, (7 * q) % 7 = 0 := by
    intro q
    omega
  have hfgen : ∀ q r : ℕ, P18121143611687322136.f1 (7 * q + r) =
      7 * (q : ℤ) + (r : ℤ) + 2 - (((2 * r) ^ 2 % 7 : ℕ) : ℤ) := by
    intro q r
    have hEq : (2 * (7 * q + r)) ^ 2 = 7 * (28 * q ^ 2 + 8 * q * r) + (2 * r) ^ 2 := by
      ring
    have hmod : (7 * (28 * q ^ 2 + 8 * q * r) + (2 * r) ^ 2) % 7 = (2 * r) ^ 2 % 7 := by
      omega
    simp only [P18121143611687322136.f1, SequenceMachineLib.memo_apply]
    rw [hEq, hmod]
    push_cast
    ring
  have hf0 : ∀ q : ℕ, P18121143611687322136.f1 (7 * q) = 7 * (q : ℤ) + 2 := by
    intro q
    have h := hfgen q 0
    rw [show ((2 * 0) ^ 2 % 7 : ℕ) = 0 by decide] at h
    push_cast at h
    simpa using h
  have hf1 : ∀ q : ℕ, P18121143611687322136.f1 (7 * q + 1) = 7 * (q : ℤ) - 1 := by
    intro q
    rw [hfgen q 1, show ((2 * 1) ^ 2 % 7 : ℕ) = 4 by decide]
    push_cast
    ring
  have hf2 : ∀ q : ℕ, P18121143611687322136.f1 (7 * q + 2) = 7 * (q : ℤ) + 2 := by
    intro q
    rw [hfgen q 2, show ((2 * 2) ^ 2 % 7 : ℕ) = 2 by decide]
    push_cast
    ring
  have hf3 : ∀ q : ℕ, P18121143611687322136.f1 (7 * q + 3) = 7 * (q : ℤ) + 4 := by
    intro q
    rw [hfgen q 3, show ((2 * 3) ^ 2 % 7 : ℕ) = 1 by decide]
    push_cast
    ring
  have hf4 : ∀ q : ℕ, P18121143611687322136.f1 (7 * q + 4) = 7 * (q : ℤ) + 5 := by
    intro q
    rw [hfgen q 4, show ((2 * 4) ^ 2 % 7 : ℕ) = 1 by decide]
    push_cast
    ring
  have hf5 : ∀ q : ℕ, P18121143611687322136.f1 (7 * q + 5) = 7 * (q : ℤ) + 5 := by
    intro q
    rw [hfgen q 5, show ((2 * 5) ^ 2 % 7 : ℕ) = 2 by decide]
    push_cast
    ring
  have hf6 : ∀ q : ℕ, P18121143611687322136.f1 (7 * q + 6) = 7 * (q : ℤ) + 4 := by
    intro q
    rw [hfgen q 6, show ((2 * 6) ^ 2 % 7 : ℕ) = 4 by decide]
    push_cast
    ring
  have hP : ∀ j : ℕ, (∀ l < j, P18121143611687322136.f1 l < P18121143611687322136.f1 j) ↔
      (j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4) := by
    intro j
    obtain ⟨q, r, hr, hj⟩ : ∃ q r : ℕ, r < 7 ∧ j = 7 * q + r :=
      ⟨j / 7, j % 7, Nat.mod_lt _ (by norm_num), by omega⟩
    subst hj
    have hmodj : (7 * q + r) % 7 = r := by omega
    rw [hmodj]
    constructor
    · intro hrec
      interval_cases r
      · simp
      · exfalso
        have hlt := hrec (7 * q) (by omega)
        rw [hf0, hf1] at hlt
        omega
      · exfalso
        have hlt := hrec (7 * q) (by omega)
        rw [hf0, hf2] at hlt
        omega
      · simp
      · simp
      · exfalso
        have hlt := hrec (7 * q + 4) (by omega)
        rw [hf4, hf5] at hlt
        omega
      · exfalso
        have hlt := hrec (7 * q + 4) (by omega)
        rw [hf4, hf6] at hlt
        omega
    · intro hdisj l hl
      obtain ⟨ql, rl, hrl, hlj⟩ : ∃ ql rl : ℕ, rl < 7 ∧ l = 7 * ql + rl :=
        ⟨l / 7, l % 7, Nat.mod_lt _ (by norm_num), by omega⟩
      subst hlj
      rcases hdisj with rfl | rfl | rfl <;>
        interval_cases rl <;>
        rw [hfgen ql _, hfgen q _] <;>
        norm_num <;>
        omega
  have hs0 : ∀ q : ℕ, Nat.count (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4) (7 * q + 1) =
      Nat.count (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4) (7 * q) + 1 := by
    intro q
    rw [show 7 * q + 1 = (7 * q) + 1 by ring, Nat.count_succ]
    simp [hmod70 q]
  have hs1 : ∀ q : ℕ, Nat.count (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4) (7 * q + 2) =
      Nat.count (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4) (7 * q + 1) + 0 := by
    intro q
    rw [show 7 * q + 2 = (7 * q + 1) + 1 by ring, Nat.count_succ]
    simp [hmod7 q 1 (by norm_num)]
  have hs2 : ∀ q : ℕ, Nat.count (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4) (7 * q + 3) =
      Nat.count (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4) (7 * q + 2) + 0 := by
    intro q
    rw [show 7 * q + 3 = (7 * q + 2) + 1 by ring, Nat.count_succ]
    simp [hmod7 q 2 (by norm_num)]
  have hs3 : ∀ q : ℕ, Nat.count (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4) (7 * q + 4) =
      Nat.count (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4) (7 * q + 3) + 1 := by
    intro q
    rw [show 7 * q + 4 = (7 * q + 3) + 1 by ring, Nat.count_succ]
    simp [hmod7 q 3 (by norm_num)]
  have hs4 : ∀ q : ℕ, Nat.count (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4) (7 * q + 5) =
      Nat.count (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4) (7 * q + 4) + 1 := by
    intro q
    rw [show 7 * q + 5 = (7 * q + 4) + 1 by ring, Nat.count_succ]
    simp [hmod7 q 4 (by norm_num)]
  have hs5 : ∀ q : ℕ, Nat.count (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4) (7 * q + 6) =
      Nat.count (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4) (7 * q + 5) + 0 := by
    intro q
    rw [show 7 * q + 6 = (7 * q + 5) + 1 by ring, Nat.count_succ]
    simp [hmod7 q 5 (by norm_num)]
  have hs6 : ∀ q : ℕ, Nat.count (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4) (7 * q + 7) =
      Nat.count (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4) (7 * q + 6) + 0 := by
    intro q
    rw [show 7 * q + 7 = (7 * q + 6) + 1 by ring, Nat.count_succ]
    simp [hmod7 q 6 (by norm_num)]
  have hcount7 : ∀ q : ℕ, Nat.count (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4) (7 * q) = 3 * q := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show 7 * (q + 1) = 7 * q + 7 by ring, hs6, hs5, hs4, hs3, hs2, hs1, hs0, ih]
      ring
  have hcount3 : ∀ q : ℕ, Nat.count (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4) (7 * q + 3) = 3 * q + 1 := by
    intro q
    rw [hs2, hs1, hs0, hcount7]
  have hcount4 : ∀ q : ℕ, Nat.count (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4) (7 * q + 4) = 3 * q + 2 := by
    intro q
    rw [hs3, hs2, hs1, hs0, hcount7]
  have hnthP0 : ∀ q : ℕ, Nat.nth (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4) (3 * q) = 7 * q := by
    intro q
    have hp : (7 * q) % 7 = 0 ∨ (7 * q) % 7 = 3 ∨ (7 * q) % 7 = 4 := by
      simp [hmod70 q]
    have h : Nat.nth (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4)
        (Nat.count (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4) (7 * q)) = 7 * q :=
      Nat.nth_count hp
    rw [hcount7 q] at h
    exact h
  have hnthP1 : ∀ q : ℕ, Nat.nth (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4) (3 * q + 1) = 7 * q + 3 := by
    intro q
    have hp : (7 * q + 3) % 7 = 0 ∨ (7 * q + 3) % 7 = 3 ∨ (7 * q + 3) % 7 = 4 := by
      simp [hmod7 q 3 (by norm_num)]
    have h : Nat.nth (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4)
        (Nat.count (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4) (7 * q + 3)) = 7 * q + 3 :=
      Nat.nth_count hp
    rw [hcount3 q] at h
    exact h
  have hnthP2 : ∀ q : ℕ, Nat.nth (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4) (3 * q + 2) = 7 * q + 4 := by
    intro q
    have hp : (7 * q + 4) % 7 = 0 ∨ (7 * q + 4) % 7 = 3 ∨ (7 * q + 4) % 7 = 4 := by
      simp [hmod7 q 4 (by norm_num)]
    have h : Nat.nth (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4)
        (Nat.count (fun j : ℕ => j % 7 = 0 ∨ j % 7 = 3 ∨ j % 7 = 4) (7 * q + 4)) = 7 * q + 4 :=
      Nat.nth_count hp
    rw [hcount4 q] at h
    exact h
  have hB0 : P13086821730108616353.a 0 = 2 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) ([2, 4, 5, 9] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (show 0 < ([2, 4, 5, 9] : List ℤ).length by norm_num)
    simpa [P13086821730108616353.a] using h
  have hB1 : P13086821730108616353.a 1 = 4 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) ([2, 4, 5, 9] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (show 1 < ([2, 4, 5, 9] : List ℤ).length by norm_num)
    simpa [P13086821730108616353.a] using h
  have hB2 : P13086821730108616353.a 2 = 5 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) ([2, 4, 5, 9] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (show 2 < ([2, 4, 5, 9] : List ℤ).length by norm_num)
    simpa [P13086821730108616353.a] using h
  have hB3 : P13086821730108616353.a 3 = 9 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) ([2, 4, 5, 9] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (show 3 < ([2, 4, 5, 9] : List ℤ).length by norm_num)
    simpa [P13086821730108616353.a] using h
  have hBrec : ∀ n : ℕ, 4 ≤ n → P13086821730108616353.a n =
      P13086821730108616353.a (n - 1) + P13086821730108616353.a (n - 3) - P13086821730108616353.a (n - 4) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le (α := ℤ) ([2, 4, 5, 9] : List ℤ)
      (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) hn
    simpa [P13086821730108616353.a, show n - 1 < n by omega, show n - 3 < n by omega, show n - 4 < n by omega] using h
  have hB4 : P13086821730108616353.a 4 = 11 := by
    rw [hBrec 4 (by norm_num)]
    norm_num [hB3, hB1, hB0]
  have hB5 : P13086821730108616353.a 5 = 12 := by
    rw [hBrec 5 (by norm_num)]
    norm_num [hB4, hB2, hB1]
  have hBtriple : ∀ q : ℕ, P13086821730108616353.a (3 * q) = 7 * (q : ℤ) + 2 ∧
      P13086821730108616353.a (3 * q + 1) = 7 * (q : ℤ) + 4 ∧
      P13086821730108616353.a (3 * q + 2) = 7 * (q : ℤ) + 5 := by
    intro q
    induction q using Nat.strong_induction_on with
    | _ q ih =>
      rcases lt_or_ge q 2 with hq | hq
      · interval_cases q
        · refine ⟨?_, ?_, ?_⟩ <;> norm_num [hB0, hB1, hB2]
        · refine ⟨?_, ?_, ?_⟩ <;> norm_num [hB3, hB4, hB5]
      · obtain ⟨q', rfl⟩ : ∃ q' : ℕ, q = q' + 2 := ⟨q - 2, by omega⟩
        obtain ⟨h1a, h1b, h1c⟩ := ih (q' + 1) (by omega)
        obtain ⟨h2a, h2b, h2c⟩ := ih q' (by omega)
        have hf1st : P13086821730108616353.a (3 * (q' + 2)) = 7 * ((q' + 2 : ℕ) : ℤ) + 2 := by
          rw [hBrec (3 * (q' + 2)) (by omega),
            show 3 * (q' + 2) - 1 = 3 * (q' + 1) + 2 by omega,
            show 3 * (q' + 2) - 3 = 3 * (q' + 1) by omega,
            show 3 * (q' + 2) - 4 = 3 * q' + 2 by omega,
            h1c, h1a, h2c]
          push_cast
          ring
        have hf2nd : P13086821730108616353.a (3 * (q' + 2) + 1) = 7 * ((q' + 2 : ℕ) : ℤ) + 4 := by
          rw [hBrec (3 * (q' + 2) + 1) (by omega),
            show 3 * (q' + 2) + 1 - 1 = 3 * (q' + 2) by omega,
            show 3 * (q' + 2) + 1 - 3 = 3 * (q' + 1) + 1 by omega,
            show 3 * (q' + 2) + 1 - 4 = 3 * (q' + 1) by omega,
            hf1st, h1b, h1a]
          push_cast
          ring
        have hf3rd : P13086821730108616353.a (3 * (q' + 2) + 2) = 7 * ((q' + 2 : ℕ) : ℤ) + 5 := by
          rw [hBrec (3 * (q' + 2) + 2) (by omega),
            show 3 * (q' + 2) + 2 - 1 = 3 * (q' + 2) + 1 by omega,
            show 3 * (q' + 2) + 2 - 3 = 3 * (q' + 1) + 2 by omega,
            show 3 * (q' + 2) + 2 - 4 = 3 * (q' + 1) + 1 by omega,
            hf2nd, h1c, h1b]
          push_cast
          ring
        exact ⟨hf1st, hf2nd, hf3rd⟩
  intro n
  obtain ⟨q, t, ht, hn⟩ : ∃ q t : ℕ, t < 3 ∧ n = 3 * q + t :=
    ⟨n / 3, n % 3, Nat.mod_lt _ (by norm_num), by omega⟩
  subst hn
  interval_cases t
  · simp only [add_zero]
    have hnth0' : Nat.nth (fun j => ∀ l < j, P18121143611687322136.f1 l < P18121143611687322136.f1 j) (3 * q) = 7 * q := by
      simp only [hP]
      exact hnthP0 q
    have hL : P18121143611687322136.a (3 * q) = 7 * (q : ℤ) + 2 := by
      simp only [P18121143611687322136.a, SequenceMachineLib.memo_apply]
      rw [SequenceMachineLib.nth_eq, hnth0', hf0]
    have hR : A047378 (3 * q + 1) = 7 * (q : ℤ) + 2 := by
      simpa [A047378] using (hBtriple q).1
    rw [hL, hR]
  · have hnth1' : Nat.nth (fun j => ∀ l < j, P18121143611687322136.f1 l < P18121143611687322136.f1 j) (3 * q + 1) = 7 * q + 3 := by
      simp only [hP]
      exact hnthP1 q
    have hL : P18121143611687322136.a (3 * q + 1) = 7 * (q : ℤ) + 4 := by
      simp only [P18121143611687322136.a, SequenceMachineLib.memo_apply]
      rw [SequenceMachineLib.nth_eq, hnth1', hf3]
    have hR : A047378 (3 * q + 1 + 1) = 7 * (q : ℤ) + 4 := by
      simpa [A047378] using (hBtriple q).2.1
    rw [hL, hR]
  · have hnth2' : Nat.nth (fun j => ∀ l < j, P18121143611687322136.f1 l < P18121143611687322136.f1 j) (3 * q + 2) = 7 * q + 4 := by
      simp only [hP]
      exact hnthP2 q
    have hL : P18121143611687322136.a (3 * q + 2) = 7 * (q : ℤ) + 5 := by
      simp only [P18121143611687322136.a, SequenceMachineLib.memo_apply]
      rw [SequenceMachineLib.nth_eq, hnth2', hf4]
    have hR : A047378 (3 * q + 2 + 1) = 7 * (q : ℤ) + 5 := by
      simpa [A047378] using (hBtriple q).2.2
    rw [hL, hR]
