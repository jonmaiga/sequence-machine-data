import Prog.A047.A0473
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[a(n-4)^a(n-1)]` with `a(0)=0, a(1)=1, a(2)=3, a(3)=1, a(4)=2` -/
theorem A047377.P15287615175219367650.correct : A047377.P15287615175219367650.Spec := by
  intro n
  have hf0 : P15287615175219367650.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 3, 1, 2] : List ℕ)
      (fun n f1 => f1 (n - 4) ^ f1 (n - 1)) (n := 0) (by norm_num)
    simpa [P15287615175219367650.f1] using h
  have hf1 : P15287615175219367650.f1 1 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 3, 1, 2] : List ℕ)
      (fun n f1 => f1 (n - 4) ^ f1 (n - 1)) (n := 1) (by norm_num)
    simpa [P15287615175219367650.f1] using h
  have hf2 : P15287615175219367650.f1 2 = 3 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 3, 1, 2] : List ℕ)
      (fun n f1 => f1 (n - 4) ^ f1 (n - 1)) (n := 2) (by norm_num)
    simpa [P15287615175219367650.f1] using h
  have hf3 : P15287615175219367650.f1 3 = 1 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 3, 1, 2] : List ℕ)
      (fun n f1 => f1 (n - 4) ^ f1 (n - 1)) (n := 3) (by norm_num)
    simpa [P15287615175219367650.f1] using h
  have hf4 : P15287615175219367650.f1 4 = 2 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 1, 3, 1, 2] : List ℕ)
      (fun n f1 => f1 (n - 4) ^ f1 (n - 1)) (n := 4) (by norm_num)
    simpa [P15287615175219367650.f1] using h
  have hrec : ∀ k, P15287615175219367650.f1 (k + 5) =
      P15287615175219367650.f1 (k + 1) ^ P15287615175219367650.f1 (k + 4) := by
    intro k
    have h := SequenceMachineLib.rec_of_le ([0, 1, 3, 1, 2] : List ℕ)
      (fun n f1 => f1 (n - 4) ^ f1 (n - 1)) (n := k + 5) (by simp)
    simpa [P15287615175219367650.f1] using h
  have hquad : ∀ k, P15287615175219367650.f1 (4 * k + 1) = 1 ∧
      P15287615175219367650.f1 (4 * k + 2) = 3 ∧
      P15287615175219367650.f1 (4 * k + 3) = 1 ∧
      P15287615175219367650.f1 (4 * k + 4) = 2 := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [hf1, hf2, hf3, hf4]
    | succ k ih =>
      obtain ⟨ih1, ih2, ih3, ih4⟩ := ih
      have h5 : P15287615175219367650.f1 (4 * k + 5) = 1 := by
        have hr := hrec (4 * k)
        rw [ih1, ih4] at hr
        simpa using hr
      have h6 : P15287615175219367650.f1 (4 * k + 6) = 3 := by
        have hr := hrec (4 * k + 1)
        have e1 : (4 * k + 1) + 5 = 4 * k + 6 := by ring
        have e2 : (4 * k + 1) + 1 = 4 * k + 2 := by ring
        have e3 : (4 * k + 1) + 4 = 4 * k + 5 := by ring
        rw [e1, e2, e3, ih2, h5] at hr
        simpa using hr
      have h7 : P15287615175219367650.f1 (4 * k + 7) = 1 := by
        have hr := hrec (4 * k + 2)
        have e1 : (4 * k + 2) + 5 = 4 * k + 7 := by ring
        have e2 : (4 * k + 2) + 1 = 4 * k + 3 := by ring
        have e3 : (4 * k + 2) + 4 = 4 * k + 6 := by ring
        rw [e1, e2, e3, ih3, h6] at hr
        simpa using hr
      have h8 : P15287615175219367650.f1 (4 * k + 8) = 2 := by
        have hr := hrec (4 * k + 3)
        have e1 : (4 * k + 3) + 5 = 4 * k + 8 := by ring
        have e2 : (4 * k + 3) + 1 = 4 * k + 4 := by ring
        have e3 : (4 * k + 3) + 4 = 4 * k + 7 := by ring
        rw [e1, e2, e3, ih4, h7] at hr
        simpa using hr
      refine ⟨?_, ?_, ?_, ?_⟩
      · have e : 4 * (k + 1) + 1 = 4 * k + 5 := by ring
        rw [e]
        exact h5
      · have e : 4 * (k + 1) + 2 = 4 * k + 6 := by ring
        rw [e]
        exact h6
      · have e : 4 * (k + 1) + 3 = 4 * k + 7 := by ring
        rw [e]
        exact h7
      · have e : 4 * (k + 1) + 4 = 4 * k + 8 := by ring
        rw [e]
        exact h8
  have hsum4 : ∀ m, P15287615175219367650.a (m + 4) =
      P15287615175219367650.a m + (P15287615175219367650.f1 (m + 1) +
        P15287615175219367650.f1 (m + 2) + P15287615175219367650.f1 (m + 3) +
        P15287615175219367650.f1 (m + 4)) := by
    intro m
    simp only [P15287615175219367650.a, SequenceMachineLib.memo_apply,
      Finset.sum_range_succ]
    ring
  have hsum7 : ∀ k r, r < 4 →
      P15287615175219367650.f1 ((4 * k + r) + 1) +
        P15287615175219367650.f1 ((4 * k + r) + 2) +
        P15287615175219367650.f1 ((4 * k + r) + 3) +
        P15287615175219367650.f1 ((4 * k + r) + 4) = 7 := by
    intro k r hr
    obtain ⟨hq1, hq2, hq3, hq4⟩ := hquad k
    obtain ⟨hq1', hq2', hq3', -⟩ := hquad (k + 1)
    interval_cases r
    · have e1 : (4 * k + 0) + 1 = 4 * k + 1 := by ring
      have e2 : (4 * k + 0) + 2 = 4 * k + 2 := by ring
      have e3 : (4 * k + 0) + 3 = 4 * k + 3 := by ring
      have e4 : (4 * k + 0) + 4 = 4 * k + 4 := by ring
      rw [e1, e2, e3, e4, hq1, hq2, hq3, hq4]
    · have e1 : (4 * k + 1) + 1 = 4 * k + 2 := by ring
      have e2 : (4 * k + 1) + 2 = 4 * k + 3 := by ring
      have e3 : (4 * k + 1) + 3 = 4 * k + 4 := by ring
      have e4 : (4 * k + 1) + 4 = 4 * (k + 1) + 1 := by ring
      rw [e1, e2, e3, e4, hq2, hq3, hq4, hq1']
    · have e1 : (4 * k + 2) + 1 = 4 * k + 3 := by ring
      have e2 : (4 * k + 2) + 2 = 4 * k + 4 := by ring
      have e3 : (4 * k + 2) + 3 = 4 * (k + 1) + 1 := by ring
      have e4 : (4 * k + 2) + 4 = 4 * (k + 1) + 2 := by ring
      rw [e1, e2, e3, e4, hq3, hq4, hq1', hq2']
    · have e1 : (4 * k + 3) + 1 = 4 * k + 4 := by ring
      have e2 : (4 * k + 3) + 2 = 4 * (k + 1) + 1 := by ring
      have e3 : (4 * k + 3) + 3 = 4 * (k + 1) + 2 := by ring
      have e4 : (4 * k + 3) + 4 = 4 * (k + 1) + 3 := by ring
      rw [e1, e2, e3, e4, hq4, hq1', hq2', hq3']
  have hE4 : ∀ n : ℕ, (((n + 4 : ℕ) : ℤ) + 1 + ⌊((n + 4 : ℕ) : ℚ) / 2⌋ +
        ⌊(((n + 4 : ℕ) : ℤ) - 2 : ℚ) / 4⌋) =
      (((n : ℤ) + 1 + ⌊(n : ℚ) / 2⌋ + ⌊((n : ℤ) - 2 : ℚ) / 4⌋)) + 7 := by
    intro n
    have e0 : ((n + 4 : ℕ) : ℤ) + 1 = ((n : ℤ) + 1) + 4 := by
      push_cast
      ring
    have e2 : ((n + 4 : ℕ) : ℚ) / 2 = (n : ℚ) / 2 + 2 := by
      push_cast
      ring
    have e4 : (((n + 4 : ℕ) : ℤ) - 2 : ℚ) / 4 =
        (((n : ℤ) - 2 : ℚ) / 4) + 1 := by
      push_cast
      ring
    have hf2 : ⌊(n : ℚ) / 2 + 2⌋ = ⌊(n : ℚ) / 2⌋ + 2 := by
      have h := Int.floor_add_intCast ((n : ℚ) / 2) (2 : ℤ)
      simpa using h
    have hf4 : ⌊((n : ℤ) - 2 : ℚ) / 4 + 1⌋ =
        ⌊((n : ℤ) - 2 : ℚ) / 4⌋ + 1 := by
      have h := Int.floor_add_intCast (((n : ℤ) - 2 : ℚ) / 4) (1 : ℤ)
      simpa using h
    rw [e0, e2, e4, hf2, hf4]
    ring
  have key : ∀ k r, r < 4 → (P15287615175219367650.a (4 * k + r) : ℤ) =
      (((4 * k + r : ℕ) : ℤ) + 1 + ⌊((4 * k + r : ℕ) : ℚ) / 2⌋ +
        ⌊(((4 * k + r : ℕ) : ℤ) - 2 : ℚ) / 4⌋) := by
    intro k
    induction k with
    | zero =>
      intro r hr
      interval_cases r <;>
        norm_num [P15287615175219367650.a, SequenceMachineLib.memo_apply,
          Finset.sum_range_succ, hf0, hf1, hf2, hf3]
    | succ k ih =>
      intro r hr
      have hidx : 4 * (k + 1) + r = (4 * k + r) + 4 := by ring
      have ha : (P15287615175219367650.a ((4 * k + r) + 4) : ℤ) =
          (P15287615175219367650.a (4 * k + r) : ℤ) + 7 := by
        have hnat := hsum4 (4 * k + r)
        rw [hsum7 k r hr] at hnat
        exact_mod_cast hnat
      rw [hidx, ha, hE4 (4 * k + r), ← ih r hr]
  obtain ⟨k, r, hn, hr⟩ : ∃ k r, n = 4 * k + r ∧ r < 4 :=
    ⟨n / 4, n % 4, (Nat.div_add_mod n 4).symm, Nat.mod_lt _ (by norm_num)⟩
  subst hn
  have h := key k r hr
  simpa only [A047377, A047377.P13747638712742402340.a,
    SequenceMachineLib.memo_apply, Nat.add_sub_cancel] using h
