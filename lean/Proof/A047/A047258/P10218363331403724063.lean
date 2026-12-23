import Prog.A047.A0472
import Mathlib.Tactic
import SequenceMachineLib
import SequenceMachineLib.Triangle

/-- `∑[4/(5-a(n-3))]` with `a(0)=0, a(1)=4, a(2)=1, a(3)=1` -/
theorem A047258.P10218363331403724063.correct : A047258.P10218363331403724063.Spec := by
  have hf0 : P10218363331403724063.f1 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℚ) [0, 4, 1, 1] (fun n f1 => 4 / (5 - f1 (n - 3))) (n := 0) (by decide)
    simpa [P10218363331403724063.f1] using h
  have hf1 : P10218363331403724063.f1 1 = 4 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℚ) [0, 4, 1, 1] (fun n f1 => 4 / (5 - f1 (n - 3))) (n := 1) (by decide)
    simpa [P10218363331403724063.f1] using h
  have hf2 : P10218363331403724063.f1 2 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℚ) [0, 4, 1, 1] (fun n f1 => 4 / (5 - f1 (n - 3))) (n := 2) (by decide)
    simpa [P10218363331403724063.f1] using h
  have hf3 : P10218363331403724063.f1 3 = 1 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℚ) [0, 4, 1, 1] (fun n f1 => 4 / (5 - f1 (n - 3))) (n := 3) (by decide)
    simpa [P10218363331403724063.f1] using h
  have hb0 : A047258.P9073791806533743364.a 0 = 0 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 4, 5, 6] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 0) (by decide)
    simpa [A047258.P9073791806533743364.a] using h
  have hb1 : A047258.P9073791806533743364.a 1 = 4 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 4, 5, 6] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 1) (by decide)
    simpa [A047258.P9073791806533743364.a] using h
  have hb2 : A047258.P9073791806533743364.a 2 = 5 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 4, 5, 6] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 2) (by decide)
    simpa [A047258.P9073791806533743364.a] using h
  have hb3 : A047258.P9073791806533743364.a 3 = 6 := by
    have h := SequenceMachineLib.rec_of_lt (α := ℤ) [0, 4, 5, 6] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := 3) (by decide)
    simpa [A047258.P9073791806533743364.a] using h
  have hf_rec : ∀ n : ℕ, 4 ≤ n → P10218363331403724063.f1 n = 4 / (5 - P10218363331403724063.f1 (n - 3)) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le (α := ℚ) [0, 4, 1, 1] (fun n f1 => 4 / (5 - f1 (n - 3))) (n := n) (by simpa using hn)
    have hlt : n - 3 < n := by omega
    simpa [P10218363331403724063.f1, hlt] using h
  have hb_rec : ∀ n : ℕ, 4 ≤ n → A047258.P9073791806533743364.a n = A047258.P9073791806533743364.a (n - 1) + A047258.P9073791806533743364.a (n - 3) - A047258.P9073791806533743364.a (n - 4) := by
    intro n hn
    have h := SequenceMachineLib.rec_of_le (α := ℤ) [0, 4, 5, 6] (fun n a => a (n - 1) + a (n - 3) - a (n - 4)) (n := n) (by simpa using hn)
    have h1 : n - 1 < n := by omega
    have h3 : n - 3 < n := by omega
    have h4 : n - 4 < n := by omega
    simpa [A047258.P9073791806533743364.a, h1, h3, h4] using h
  have hf4 : P10218363331403724063.f1 4 = 4 := by
    rw [hf_rec 4 (by norm_num)]
    show (4 : ℚ) / (5 - P10218363331403724063.f1 1) = 4
    rw [hf1]
    norm_num
  have hf5 : P10218363331403724063.f1 5 = 1 := by
    rw [hf_rec 5 (by norm_num)]
    show (4 : ℚ) / (5 - P10218363331403724063.f1 2) = 1
    rw [hf2]
    norm_num
  have hf6 : P10218363331403724063.f1 6 = 1 := by
    rw [hf_rec 6 (by norm_num)]
    show (4 : ℚ) / (5 - P10218363331403724063.f1 3) = 1
    rw [hf3]
    norm_num
  have hfper_aux : ∀ N n : ℕ, n ≤ N → 1 ≤ n → P10218363331403724063.f1 (n + 3) = P10218363331403724063.f1 n := by
    intro N
    induction N with
    | zero =>
      intro n hnN hn1
      exfalso
      omega
    | succ N IH =>
      intro n hnN hn1
      by_cases hle : n ≤ 3
      · interval_cases n
        · show P10218363331403724063.f1 4 = P10218363331403724063.f1 1
          rw [hf4, hf1]
        · show P10218363331403724063.f1 5 = P10218363331403724063.f1 2
          rw [hf5, hf2]
        · show P10218363331403724063.f1 6 = P10218363331403724063.f1 3
          rw [hf6, hf3]
      · have hn4 : 4 ≤ n := by omega
        have IH' := IH (n - 3) (by omega) (by omega)
        have e : n - 3 + 3 = n := by omega
        rw [e] at IH'
        have eq1 : P10218363331403724063.f1 (n + 3) = 4 / (5 - P10218363331403724063.f1 n) := by
          have h := hf_rec (n + 3) (by omega)
          have e2 : n + 3 - 3 = n := by omega
          rw [e2] at h
          exact h
        have eq2 : P10218363331403724063.f1 n = 4 / (5 - P10218363331403724063.f1 (n - 3)) := hf_rec n hn4
        calc P10218363331403724063.f1 (n + 3) = 4 / (5 - P10218363331403724063.f1 n) := eq1
          _ = 4 / (5 - P10218363331403724063.f1 (n - 3)) := by rw [IH']
          _ = P10218363331403724063.f1 n := eq2.symm
  have hfper : ∀ n : ℕ, 1 ≤ n → P10218363331403724063.f1 (n + 3) = P10218363331403724063.f1 n := by
    intro n hn
    exact hfper_aux n n (le_refl n) hn
  have ha_succ : ∀ n : ℕ, P10218363331403724063.a (n + 1) = P10218363331403724063.a n + P10218363331403724063.f1 (n + 1) := by
    intro n
    simp only [P10218363331403724063.a, SequenceMachineLib.memo_apply]
    rw [Finset.sum_range_succ]
  have ha0 : P10218363331403724063.a 0 = 0 := by
    simp only [P10218363331403724063.a, SequenceMachineLib.memo_apply]
    simp [hf0]
  have ha1 : P10218363331403724063.a 1 = 4 := by
    have h : P10218363331403724063.a 1 = P10218363331403724063.a 0 + P10218363331403724063.f1 1 := ha_succ 0
    rw [h, ha0, hf1]
    norm_num
  have ha2 : P10218363331403724063.a 2 = 5 := by
    have h : P10218363331403724063.a 2 = P10218363331403724063.a 1 + P10218363331403724063.f1 2 := ha_succ 1
    rw [h, ha1, hf2]
    norm_num
  have ha3 : P10218363331403724063.a 3 = 6 := by
    have h : P10218363331403724063.a 3 = P10218363331403724063.a 2 + P10218363331403724063.f1 3 := ha_succ 2
    rw [h, ha2, hf3]
    norm_num
  have hmain_aux : ∀ N n : ℕ, n ≤ N → P10218363331403724063.a n = (A047258.P9073791806533743364.a n : ℚ) := by
    intro N
    induction N with
    | zero =>
      intro n hn
      have hn0 : n = 0 := by omega
      subst hn0
      rw [ha0, hb0]
      norm_num
    | succ N IH =>
      intro n hnN
      by_cases hle : n ≤ 3
      · interval_cases n
        · rw [ha0, hb0]
          norm_num
        · rw [ha1, hb1]
          norm_num
        · rw [ha2, hb2]
          norm_num
        · rw [ha3, hb3]
          norm_num
      · have hn4 : 4 ≤ n := by omega
        have IH1 := IH (n - 1) (by omega)
        have IH3 := IH (n - 3) (by omega)
        have IH4 := IH (n - 4) (by omega)
        have hfn : P10218363331403724063.f1 n = P10218363331403724063.f1 (n - 3) := by
          have h := hfper (n - 3) (by omega)
          have e : n - 3 + 3 = n := by omega
          rw [e] at h
          exact h
        have ha_step : P10218363331403724063.a n = P10218363331403724063.a (n - 1) + P10218363331403724063.f1 n := by
          have h := ha_succ (n - 1)
          have e : n - 1 + 1 = n := by omega
          rw [e] at h
          exact h
        have ha3eq : P10218363331403724063.a (n - 3) = P10218363331403724063.a (n - 4) + P10218363331403724063.f1 (n - 3) := by
          have h := ha_succ (n - 4)
          have e : n - 4 + 1 = n - 3 := by omega
          rw [e] at h
          exact h
        have hbn := hb_rec n hn4
        calc P10218363331403724063.a n = P10218363331403724063.a (n - 1) + P10218363331403724063.f1 (n - 3) := by rw [ha_step, hfn]
          _ = P10218363331403724063.a (n - 1) + P10218363331403724063.a (n - 3) - P10218363331403724063.a (n - 4) := by
            rw [ha3eq]
            ring
          _ = (A047258.P9073791806533743364.a (n - 1) : ℚ) + (A047258.P9073791806533743364.a (n - 3) : ℚ) - (A047258.P9073791806533743364.a (n - 4) : ℚ) := by rw [IH1, IH3, IH4]
          _ = ((A047258.P9073791806533743364.a (n - 1) + A047258.P9073791806533743364.a (n - 3) - A047258.P9073791806533743364.a (n - 4) : ℤ) : ℚ) := by
            push_cast
            ring
          _ = (A047258.P9073791806533743364.a n : ℚ) := by rw [hbn]
  intro n
  have h := hmain_aux n n (le_refl n)
  simpa [A047258] using h
