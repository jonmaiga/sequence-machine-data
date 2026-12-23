import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `record[2*n-a(n-3)]` with `a(0)=0, a(1)=4, a(2)=5` -/
theorem A047258.P8031500515762346696.correct : A047258.P8031500515762346696.Spec := by
  have hf0 : P8031500515762346696.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 4, 5] : List ℤ) (fun n f1 => (2 * n : ℤ) - f1 (n - 3)) (show 0 < ([0, 4, 5] : List ℤ).length by decide)
    simpa [P8031500515762346696.f1] using h
  have hf1 : P8031500515762346696.f1 1 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 4, 5] : List ℤ) (fun n f1 => (2 * n : ℤ) - f1 (n - 3)) (show 1 < ([0, 4, 5] : List ℤ).length by decide)
    simpa [P8031500515762346696.f1] using h
  have hf2 : P8031500515762346696.f1 2 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 4, 5] : List ℤ) (fun n f1 => (2 * n : ℤ) - f1 (n - 3)) (show 2 < ([0, 4, 5] : List ℤ).length by decide)
    simpa [P8031500515762346696.f1] using h
  have hf_step : ∀ n, 3 ≤ n → P8031500515762346696.f1 n = 2 * (n : ℤ) - P8031500515762346696.f1 (n - 3) := by
    intro n hn
    have hle := SequenceMachineLib.rec_of_le ([0, 4, 5] : List ℤ) (fun n f1 => (2 * n : ℤ) - f1 (n - 3)) (show ([0, 4, 5] : List ℤ).length ≤ n by simpa using hn)
    simp only [P8031500515762346696.f1]
    rw [hle]
    simp [show n - 3 < n by omega]
  have hf3 : P8031500515762346696.f1 3 = 6 := by
    have h := hf_step 3 (by omega)
    rw [show 3 - 3 = 0 by omega, hf0] at h
    simpa using h
  have hf4 : P8031500515762346696.f1 4 = 4 := by
    have h := hf_step 4 (by omega)
    rw [show 4 - 3 = 1 by omega, hf1] at h
    simpa using h
  have hf5 : P8031500515762346696.f1 5 = 5 := by
    have h := hf_step 5 (by omega)
    rw [show 5 - 3 = 2 by omega, hf2] at h
    simpa using h
  have hfP : ∀ m,
      P8031500515762346696.f1 (6 * m) = 6 * (m : ℤ) ∧
      P8031500515762346696.f1 (6 * m + 1) = 6 * (m : ℤ) + 4 ∧
      P8031500515762346696.f1 (6 * m + 2) = 6 * (m : ℤ) + 5 ∧
      P8031500515762346696.f1 (6 * m + 3) = 6 * (m : ℤ) + 6 ∧
      P8031500515762346696.f1 (6 * m + 4) = 6 * (m : ℤ) + 4 ∧
      P8031500515762346696.f1 (6 * m + 5) = 6 * (m : ℤ) + 5 := by
    intro m
    induction m with
    | zero =>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa using hf0
      · simpa using hf1
      · simpa using hf2
      · simpa using hf3
      · simpa using hf4
      · simpa using hf5
    | succ m ih =>
      obtain ⟨a0, a1, a2, a3, a4, a5⟩ := ih
      have g0 : P8031500515762346696.f1 (6 * m + 6) = 6 * (m : ℤ) + 6 := by
        rw [hf_step (6 * m + 6) (by omega), show 6 * m + 6 - 3 = 6 * m + 3 by omega, a3]
        push_cast
        ring
      have g1 : P8031500515762346696.f1 (6 * m + 7) = 6 * (m : ℤ) + 10 := by
        rw [hf_step (6 * m + 7) (by omega), show 6 * m + 7 - 3 = 6 * m + 4 by omega, a4]
        push_cast
        ring
      have g2 : P8031500515762346696.f1 (6 * m + 8) = 6 * (m : ℤ) + 11 := by
        rw [hf_step (6 * m + 8) (by omega), show 6 * m + 8 - 3 = 6 * m + 5 by omega, a5]
        push_cast
        ring
      have g3 : P8031500515762346696.f1 (6 * m + 9) = 6 * (m : ℤ) + 12 := by
        rw [hf_step (6 * m + 9) (by omega), show 6 * m + 9 - 3 = 6 * m + 6 by omega, g0]
        push_cast
        ring
      have g4 : P8031500515762346696.f1 (6 * m + 10) = 6 * (m : ℤ) + 10 := by
        rw [hf_step (6 * m + 10) (by omega), show 6 * m + 10 - 3 = 6 * m + 7 by omega, g1]
        push_cast
        ring
      have g5 : P8031500515762346696.f1 (6 * m + 11) = 6 * (m : ℤ) + 11 := by
        rw [hf_step (6 * m + 11) (by omega), show 6 * m + 11 - 3 = 6 * m + 8 by omega, g2]
        push_cast
        ring
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [show 6 * (m + 1) = 6 * m + 6 by ring, g0]
        push_cast
        ring
      · rw [show 6 * (m + 1) + 1 = 6 * m + 7 by ring, g1]
        push_cast
        ring
      · rw [show 6 * (m + 1) + 2 = 6 * m + 8 by ring, g2]
        push_cast
        ring
      · rw [show 6 * (m + 1) + 3 = 6 * m + 9 by ring, g3]
        push_cast
        ring
      · rw [show 6 * (m + 1) + 4 = 6 * m + 10 by ring, g4]
        push_cast
        ring
      · rw [show 6 * (m + 1) + 5 = 6 * m + 11 by ring, g5]
        push_cast
        ring
  have hb0 : P9073791806533743364.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 4, 5, 6] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (show 0 < ([0, 4, 5, 6] : List ℤ).length by decide)
    simpa [P9073791806533743364.a] using h
  have hb1 : P9073791806533743364.a 1 = 4 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 4, 5, 6] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (show 1 < ([0, 4, 5, 6] : List ℤ).length by decide)
    simpa [P9073791806533743364.a] using h
  have hb2 : P9073791806533743364.a 2 = 5 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 4, 5, 6] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (show 2 < ([0, 4, 5, 6] : List ℤ).length by decide)
    simpa [P9073791806533743364.a] using h
  have hb3 : P9073791806533743364.a 3 = 6 := by
    have h := SequenceMachineLib.rec_of_lt ([0, 4, 5, 6] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (show 3 < ([0, 4, 5, 6] : List ℤ).length by decide)
    simpa [P9073791806533743364.a] using h
  have hb_step : ∀ n, 4 ≤ n → P9073791806533743364.a n = P9073791806533743364.a (n - 1) + P9073791806533743364.a (n - 3) - P9073791806533743364.a (n - 4) := by
    intro n hn
    have hle := SequenceMachineLib.rec_of_le ([0, 4, 5, 6] : List ℤ) (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (show ([0, 4, 5, 6] : List ℤ).length ≤ n by simpa using hn)
    simp only [P9073791806533743364.a]
    rw [hle]
    simp [show n - 1 < n by omega, show n - 3 < n by omega, show n - 4 < n by omega]
  have hbP : ∀ m,
      P9073791806533743364.a (3 * m) = 6 * (m : ℤ) ∧
      P9073791806533743364.a (3 * m + 1) = 6 * (m : ℤ) + 4 ∧
      P9073791806533743364.a (3 * m + 2) = 6 * (m : ℤ) + 5 ∧
      P9073791806533743364.a (3 * m + 3) = 6 * (m : ℤ) + 6 := by
    intro m
    induction m with
    | zero =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa using hb0
      · simpa using hb1
      · simpa using hb2
      · simpa using hb3
    | succ m ih =>
      obtain ⟨a0, a1, a2, a3⟩ := ih
      have c4 : P9073791806533743364.a (3 * m + 4) = 6 * (m : ℤ) + 10 := by
        rw [hb_step (3 * m + 4) (by omega), show 3 * m + 4 - 1 = 3 * m + 3 by omega, show 3 * m + 4 - 3 = 3 * m + 1 by omega, show 3 * m + 4 - 4 = 3 * m by omega, a3, a1, a0]
        push_cast
        ring
      have c5 : P9073791806533743364.a (3 * m + 5) = 6 * (m : ℤ) + 11 := by
        rw [hb_step (3 * m + 5) (by omega), show 3 * m + 5 - 1 = 3 * m + 4 by omega, show 3 * m + 5 - 3 = 3 * m + 2 by omega, show 3 * m + 5 - 4 = 3 * m + 1 by omega, c4, a2, a1]
        push_cast
        ring
      have c6 : P9073791806533743364.a (3 * m + 6) = 6 * (m : ℤ) + 12 := by
        rw [hb_step (3 * m + 6) (by omega), show 3 * m + 6 - 1 = 3 * m + 5 by omega, show 3 * m + 6 - 3 = 3 * m + 3 by omega, show 3 * m + 6 - 4 = 3 * m + 2 by omega, c5, a3, a2]
        push_cast
        ring
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [show 3 * (m + 1) = 3 * m + 3 by ring, a3]
        push_cast
        ring
      · rw [show 3 * (m + 1) + 1 = 3 * m + 4 by ring, c4]
        push_cast
        ring
      · rw [show 3 * (m + 1) + 2 = 3 * m + 5 by ring, c5]
        push_cast
        ring
      · rw [show 3 * (m + 1) + 3 = 3 * m + 6 by ring, c6]
        push_cast
        ring
  have hrec_iff : ∀ j, (∀ l < j, P8031500515762346696.f1 l < P8031500515762346696.f1 j) ↔ (j = 0 ∨ j % 6 = 1 ∨ j % 6 = 2 ∨ j % 6 = 3) := by
    intro j
    obtain ⟨m, r, hr, hje⟩ : ∃ m r, r < 6 ∧ j = 6 * m + r := ⟨j / 6, j % 6, Nat.mod_lt j (by norm_num), by omega⟩
    constructor
    · intro hj
      interval_cases r
      · by_cases hm : m = 0
        · subst hm
          left
          omega
        · exfalso
          obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
          have hlt := hj (6 * m' + 3) (by omega)
          obtain ⟨_, _, _, hc3, _, _⟩ := hfP m'
          obtain ⟨hc0, _, _, _, _, _⟩ := hfP (m' + 1)
          rw [hje, show 6 * (m' + 1) + 0 = 6 * (m' + 1) by ring, hc0, hc3] at hlt
          omega
      · right
        left
        omega
      · right
        right
        left
        omega
      · right
        right
        right
        omega
      · exfalso
        have hlt := hj (6 * m + 3) (by omega)
        obtain ⟨_, _, _, hc3, hc4, _⟩ := hfP m
        rw [hje, hc4, hc3] at hlt
        omega
      · exfalso
        have hlt := hj (6 * m + 3) (by omega)
        obtain ⟨_, _, _, hc3, _, hc5⟩ := hfP m
        rw [hje, hc5, hc3] at hlt
        omega
    · intro hj l hl
      obtain ⟨m', r', hr', hle⟩ : ∃ m' r', r' < 6 ∧ l = 6 * m' + r' := ⟨l / 6, l % 6, Nat.mod_lt l (by norm_num), by omega⟩
      obtain ⟨hm0, hm1, hm2, hm3, hm4, hm5⟩ := hfP m
      obtain ⟨hn0, hn1, hn2, hn3, hn4, hn5⟩ := hfP m'
      interval_cases r <;> interval_cases r' <;> simp only [hje, hle, add_zero, hm0, hm1, hm2, hm3, hm4, hm5, hn0, hn1, hn2, hn3, hn4, hn5] at hl ⊢ <;> omega
  have hfun : (fun j => ∀ l < j, P8031500515762346696.f1 l < P8031500515762346696.f1 j) = (fun j => j = 0 ∨ j % 6 = 1 ∨ j % 6 = 2 ∨ j % 6 = 3) := by
    funext j
    exact propext (hrec_iff j)
  have hunb_gt : ∀ a, ∃ b, a < b ∧ (fun j => j = 0 ∨ j % 6 = 1 ∨ j % 6 = 2 ∨ j % 6 = 3) b := by
    intro a
    refine ⟨6 * a + 1, by omega, ?_⟩
    show 6 * a + 1 = 0 ∨ (6 * a + 1) % 6 = 1 ∨ (6 * a + 1) % 6 = 2 ∨ (6 * a + 1) % 6 = 3
    omega
  have hinf : {j | (fun j => j = 0 ∨ j % 6 = 1 ∨ j % 6 = 2 ∨ j % 6 = 3) j}.Infinite := by
    intro hfin
    obtain ⟨B, hB⟩ := hfin.bddAbove
    obtain ⟨x, hx1, hx2⟩ := hunb_gt (B + 1)
    have hle : x ≤ B := hB hx2
    omega
  have hcounts : ∀ m,
      Nat.count (fun j => j = 0 ∨ j % 6 = 1 ∨ j % 6 = 2 ∨ j % 6 = 3) (6 * m + 1) = 3 * m + 1 ∧
      Nat.count (fun j => j = 0 ∨ j % 6 = 1 ∨ j % 6 = 2 ∨ j % 6 = 3) (6 * m + 2) = 3 * m + 2 ∧
      Nat.count (fun j => j = 0 ∨ j % 6 = 1 ∨ j % 6 = 2 ∨ j % 6 = 3) (6 * m + 3) = 3 * m + 3 ∧
      Nat.count (fun j => j = 0 ∨ j % 6 = 1 ∨ j % 6 = 2 ∨ j % 6 = 3) (6 * m + 4) = 3 * m + 4 := by
    intro m
    induction m with
    | zero =>
      have c0 : Nat.count (fun j => j = 0 ∨ j % 6 = 1 ∨ j % 6 = 2 ∨ j % 6 = 3) 0 = 0 := by simp
      have c1 : Nat.count (fun j => j = 0 ∨ j % 6 = 1 ∨ j % 6 = 2 ∨ j % 6 = 3) 1 = 1 := by
        rw [show (1 : ℕ) = 0 + 1 by rfl, Nat.count_succ, c0]
        simp
      have c2 : Nat.count (fun j => j = 0 ∨ j % 6 = 1 ∨ j % 6 = 2 ∨ j % 6 = 3) 2 = 2 := by
        rw [show (2 : ℕ) = 1 + 1 by rfl, Nat.count_succ, c1]
        simp
      have c3 : Nat.count (fun j => j = 0 ∨ j % 6 = 1 ∨ j % 6 = 2 ∨ j % 6 = 3) 3 = 3 := by
        rw [show (3 : ℕ) = 2 + 1 by rfl, Nat.count_succ, c2]
        simp
      have c4 : Nat.count (fun j => j = 0 ∨ j % 6 = 1 ∨ j % 6 = 2 ∨ j % 6 = 3) 4 = 4 := by
        rw [show (4 : ℕ) = 3 + 1 by rfl, Nat.count_succ, c3]
        simp
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa using c1
      · simpa using c2
      · simpa using c3
      · simpa using c4
    | succ m ih =>
      obtain ⟨ih1, ih2, ih3, ih4⟩ := ih
      have hq4f : ¬ (fun j => j = 0 ∨ j % 6 = 1 ∨ j % 6 = 2 ∨ j % 6 = 3) (6 * m + 4) := by
        show ¬(6 * m + 4 = 0 ∨ (6 * m + 4) % 6 = 1 ∨ (6 * m + 4) % 6 = 2 ∨ (6 * m + 4) % 6 = 3)
        omega
      have hq5f : ¬ (fun j => j = 0 ∨ j % 6 = 1 ∨ j % 6 = 2 ∨ j % 6 = 3) (6 * m + 5) := by
        show ¬(6 * m + 5 = 0 ∨ (6 * m + 5) % 6 = 1 ∨ (6 * m + 5) % 6 = 2 ∨ (6 * m + 5) % 6 = 3)
        omega
      have hq6f : ¬ (fun j => j = 0 ∨ j % 6 = 1 ∨ j % 6 = 2 ∨ j % 6 = 3) (6 * m + 6) := by
        show ¬(6 * m + 6 = 0 ∨ (6 * m + 6) % 6 = 1 ∨ (6 * m + 6) % 6 = 2 ∨ (6 * m + 6) % 6 = 3)
        omega
      have hq7t : (fun j => j = 0 ∨ j % 6 = 1 ∨ j % 6 = 2 ∨ j % 6 = 3) (6 * m + 7) := by
        show 6 * m + 7 = 0 ∨ (6 * m + 7) % 6 = 1 ∨ (6 * m + 7) % 6 = 2 ∨ (6 * m + 7) % 6 = 3
        omega
      have hq8t : (fun j => j = 0 ∨ j % 6 = 1 ∨ j % 6 = 2 ∨ j % 6 = 3) (6 * m + 8) := by
        show 6 * m + 8 = 0 ∨ (6 * m + 8) % 6 = 1 ∨ (6 * m + 8) % 6 = 2 ∨ (6 * m + 8) % 6 = 3
        omega
      have hq9t : (fun j => j = 0 ∨ j % 6 = 1 ∨ j % 6 = 2 ∨ j % 6 = 3) (6 * m + 9) := by
        show 6 * m + 9 = 0 ∨ (6 * m + 9) % 6 = 1 ∨ (6 * m + 9) % 6 = 2 ∨ (6 * m + 9) % 6 = 3
        omega
      have e5 : Nat.count (fun j => j = 0 ∨ j % 6 = 1 ∨ j % 6 = 2 ∨ j % 6 = 3) (6 * m + 5) = 3 * m + 4 := by
        rw [show 6 * m + 5 = (6 * m + 4) + 1 by ring, Nat.count_succ, ih4]
        simp [hq4f]
      have e6 : Nat.count (fun j => j = 0 ∨ j % 6 = 1 ∨ j % 6 = 2 ∨ j % 6 = 3) (6 * m + 6) = 3 * m + 4 := by
        rw [show 6 * m + 6 = (6 * m + 5) + 1 by ring, Nat.count_succ, e5]
        simp [hq5f]
      have e7 : Nat.count (fun j => j = 0 ∨ j % 6 = 1 ∨ j % 6 = 2 ∨ j % 6 = 3) (6 * m + 7) = 3 * m + 4 := by
        rw [show 6 * m + 7 = (6 * m + 6) + 1 by ring, Nat.count_succ, e6]
        simp [hq6f]
      have e8 : Nat.count (fun j => j = 0 ∨ j % 6 = 1 ∨ j % 6 = 2 ∨ j % 6 = 3) (6 * m + 8) = 3 * m + 5 := by
        rw [show 6 * m + 8 = (6 * m + 7) + 1 by ring, Nat.count_succ, e7]
        simp [hq7t]
      have e9 : Nat.count (fun j => j = 0 ∨ j % 6 = 1 ∨ j % 6 = 2 ∨ j % 6 = 3) (6 * m + 9) = 3 * m + 6 := by
        rw [show 6 * m + 9 = (6 * m + 8) + 1 by ring, Nat.count_succ, e8]
        simp [hq8t]
      have e10 : Nat.count (fun j => j = 0 ∨ j % 6 = 1 ∨ j % 6 = 2 ∨ j % 6 = 3) (6 * m + 10) = 3 * m + 7 := by
        rw [show 6 * m + 10 = (6 * m + 9) + 1 by ring, Nat.count_succ, e9]
        simp [hq9t]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [show 6 * (m + 1) + 1 = 6 * m + 7 by ring, e7]
        omega
      · rw [show 6 * (m + 1) + 2 = 6 * m + 8 by ring, e8]
        omega
      · rw [show 6 * (m + 1) + 3 = 6 * m + 9 by ring, e9]
        omega
      · rw [show 6 * (m + 1) + 4 = 6 * m + 10 by ring, e10]
        omega
  have hnth0 : Nat.nth (fun j => j = 0 ∨ j % 6 = 1 ∨ j % 6 = 2 ∨ j % 6 = 3) 0 = 0 := by
    have hq0 : (fun j => j = 0 ∨ j % 6 = 1 ∨ j % 6 = 2 ∨ j % 6 = 3) 0 := by
      show (0 : ℕ) = 0 ∨ (0 : ℕ) % 6 = 1 ∨ (0 : ℕ) % 6 = 2 ∨ (0 : ℕ) % 6 = 3
      omega
    have h1 : Nat.nth (fun j => j = 0 ∨ j % 6 = 1 ∨ j % 6 = 2 ∨ j % 6 = 3) (Nat.count (fun j => j = 0 ∨ j % 6 = 1 ∨ j % 6 = 2 ∨ j % 6 = 3) 0) = 0 := by
      first
        | apply Nat.nth_count <;> assumption
        | apply Nat.nth_count_of_infinite <;> assumption
        | apply Nat.nth_count_of_forall_exists <;> assumption
    have hc0 : Nat.count (fun j => j = 0 ∨ j % 6 = 1 ∨ j % 6 = 2 ∨ j % 6 = 3) 0 = 0 := by simp
    rw [hc0] at h1
    exact h1
  have hnth_block : ∀ m s, s < 3 → Nat.nth (fun j => j = 0 ∨ j % 6 = 1 ∨ j % 6 = 2 ∨ j % 6 = 3) (3 * m + s + 1) = 6 * m + s + 1 := by
    intro m s hs
    have hqtrue : (fun j => j = 0 ∨ j % 6 = 1 ∨ j % 6 = 2 ∨ j % 6 = 3) (6 * m + s + 1) := by
      show 6 * m + s + 1 = 0 ∨ (6 * m + s + 1) % 6 = 1 ∨ (6 * m + s + 1) % 6 = 2 ∨ (6 * m + s + 1) % 6 = 3
      omega
    have hcount_eq : Nat.count (fun j => j = 0 ∨ j % 6 = 1 ∨ j % 6 = 2 ∨ j % 6 = 3) (6 * m + s + 1) = 3 * m + s + 1 := by
      interval_cases s
      · rw [show 6 * m + 0 + 1 = 6 * m + 1 by ring, show 3 * m + 0 + 1 = 3 * m + 1 by ring]
        exact (hcounts m).1
      · rw [show 6 * m + 1 + 1 = 6 * m + 2 by ring, show 3 * m + 1 + 1 = 3 * m + 2 by ring]
        exact (hcounts m).2.1
      · rw [show 6 * m + 2 + 1 = 6 * m + 3 by ring, show 3 * m + 2 + 1 = 3 * m + 3 by ring]
        exact (hcounts m).2.2.1
    have h1 : Nat.nth (fun j => j = 0 ∨ j % 6 = 1 ∨ j % 6 = 2 ∨ j % 6 = 3) (Nat.count (fun j => j = 0 ∨ j % 6 = 1 ∨ j % 6 = 2 ∨ j % 6 = 3) (6 * m + s + 1)) = 6 * m + s + 1 := by
      first
        | apply Nat.nth_count <;> assumption
        | apply Nat.nth_count_of_infinite <;> assumption
        | apply Nat.nth_count_of_forall_exists <;> assumption
    rw [hcount_eq] at h1
    exact h1
  intro n
  have hRHS : A047258 (n + 1) = P9073791806533743364.a n := by simp [A047258]
  rw [hRHS]
  by_cases hn : n = 0
  · subst hn
    simp only [P8031500515762346696.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq, hfun, hnth0]
    rw [hf0, hb0]
  · obtain ⟨m, s, hs, rfl⟩ : ∃ m s, s < 3 ∧ n = 3 * m + s + 1 := ⟨(n - 1) / 3, (n - 1) % 3, Nat.mod_lt _ (by norm_num), by omega⟩
    simp only [P8031500515762346696.a, SequenceMachineLib.memo_apply, SequenceMachineLib.nth_eq, hfun, hnth_block m s hs]
    obtain ⟨hf_0, hf_1, hf_2, hf_3, hf_4, hf_5⟩ := hfP m
    obtain ⟨hb_0, hb_1, hb_2, hb_3⟩ := hbP m
    interval_cases s
    · rw [show 6 * m + 0 + 1 = 6 * m + 1 by ring, show 3 * m + 0 + 1 = 3 * m + 1 by ring, hf_1, hb_1]
    · rw [show 6 * m + 1 + 1 = 6 * m + 2 by ring, show 3 * m + 1 + 1 = 3 * m + 2 by ring, hf_2, hb_2]
    · rw [show 6 * m + 2 + 1 = 6 * m + 3 by ring, show 3 * m + 2 + 1 = 3 * m + 3 by ring, hf_3, hb_3]
